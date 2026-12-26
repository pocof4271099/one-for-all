package com.oneforall.oneforall.bridge

import android.content.Context
import android.net.Uri
import android.os.Process
import android.os.SystemClock
import android.system.Os
import android.util.Log
import android.webkit.CookieManager
import com.oneforall.oneforall.nativebridge.NativeRustBridge
import com.oneforall.oneforall.ui.browser.BrowserTabManager
import com.yausername.youtubedl_android.YoutubeDL
import com.yausername.youtubedl_android.YoutubeDLRequest
import java.io.File
import java.util.Locale
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CountDownLatch
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import java.util.concurrent.atomic.AtomicReference
import kotlinx.coroutines.CompletableDeferred
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlinx.coroutines.sync.Mutex
import kotlinx.coroutines.sync.withLock
import kotlinx.coroutines.withContext
import kotlinx.coroutines.withTimeoutOrNull

/**
 * Thin process bridge for `youtubedl-android` (embedded CPython, `yt-dlp` and QuickJS). No media
 * parsing or ranking happens here: JSON and progress counts go straight to the Rust core.
 *
 * - A missing or pre-2026 `yt-dlp` is updated at startup, and the first YouTube call waits for it.
 * - Metadata strategy 0 names its player clients; strategies 1 and 2 use `yt-dlp`'s defaults.
 *   Android clients are excluded everywhere, and HLS and DASH are never skipped.
 * - Track downloads always fetch a single stream (no `+` merge, no FFmpeg), in up to three tiers.
 * - Clearnet YouTube always connects directly, even when the Orbot toggle is on.
 */
object YtDlpEngineBridge {
  private const val TAG = "YtDlpEngineBridge"
  private const val UPDATE_STAMP_FILE = "yt_dlp_nightly_update_ts"
  private const val COOKIES_CACHE_FILE = "yt_cookies.txt"
  private const val YTDLP_CACHE_DIR_NAME = "ytdlp_cache"
  private const val UPDATE_INTERVAL_MS = 12L * 60L * 60L * 1000L
  private const val BACKGROUND_UPDATE_DELAY_MS = 30_000L
  private const val MIN_YTDLP_VERSION = "2026.01.01"
  private const val FRESH_UPDATE_TIMEOUT_MS = 15_000L
  private const val FRESH_UPDATE_RETRY_MS = 60_000L
  private const val PROGRESS_EMIT_INTERVAL_MS = 200L
  private const val POT_CLIENTS = "mweb,web_safari,tv,web"
  private const val NO_POT_CLIENTS = "web_safari,ios,tv,mweb"
  private const val RETRY_CLIENTS = "web_safari,ios,tv"
  private const val LAST_RESORT_CLIENTS = "web_safari,ios,tv,web,default"
  private const val EXCLUDED_CLIENTS = "-android,-android_vr"
  private const val SLIM_JSON_PRINT_TEMPLATE =
    "%(.{id,title,duration,thumbnail,webpage_url,uploader,channel,formats})j"
  private val ALLOWED_FORWARD_HEADERS = setOf("referer", "user-agent", "origin")

  private val LOGIN_COOKIE_NAMES = setOf("SAPISID", "__Secure-3PAPISID")
  private val VIDEO_4K_ITAGS = setOf("401", "313", "315", "337", "571")
  private val VIDEO_2K_ITAGS = setOf("400", "271", "308", "336")
  private const val MAX_ERROR_SUMMARY_CHARS = 400

  // Lazily compiled so attachApplicationContext() during Application.onCreate() does zero regex work
  private val extractorValueRegex by lazy(LazyThreadSafetyMode.PUBLICATION) {
    Regex("^[A-Za-z0-9_%=+/.-]{1,1024}$")
  }
  private val ytDlpDateRegex by lazy(LazyThreadSafetyMode.PUBLICATION) {
    Regex("""\d{4}\.\d{2}\.\d{2}""")
  }
  private val validFormatIdRegex by lazy(LazyThreadSafetyMode.PUBLICATION) {
    Regex("^[A-Za-z0-9_+.-]{1,64}$")
  }
  private val safeHostRegex by lazy(LazyThreadSafetyMode.PUBLICATION) {
    Regex("^[A-Za-z0-9._:\\[\\]-]{1,128}$")
  }
  private val totalSizeRegex by lazy(LazyThreadSafetyMode.PUBLICATION) {
    Regex(
      """of\s+~?\s*([0-9]+(?:\.[0-9]+)?)\s*(KiB|MiB|GiB|TiB|KB|MB|GB|TB|B)\b""",
      RegexOption.IGNORE_CASE,
    )
  }

  private data class ActiveFetchState(
    val seq: Long,
    val videoId: String?,
    @Volatile var processId: String,
    val isDownloadPinned: Boolean,
    val exitedLatch: CountDownLatch = CountDownLatch(1),
  )

  private data class TrackAttemptResult(
    val succeeded: Boolean,
    val cancelled: Boolean = false,
    val errorText: String = "",
  )

  private val bgScope by lazy(LazyThreadSafetyMode.PUBLICATION) {
    CoroutineScope(SupervisorJob() + Dispatchers.IO)
  }
  private val initMutex by lazy(LazyThreadSafetyMode.PUBLICATION) { Mutex() }
  private val fetchSlotLock = Any()
  private val updateLock = Any()
  private val updateScheduled = AtomicBoolean(false)
  private val runningExecutions = AtomicInteger(0)
  private val freshUpdate = AtomicReference<CompletableDeferred<Boolean>?>(null)
  private val blockedUpdate = AtomicReference<CompletableDeferred<Boolean>?>(null)
  private val cookieFileLock = Any()
  @Volatile private var lastFreshFailureMs = 0L
  @Volatile private var writtenCookieSignature = 0
  private val procSeq = AtomicLong(0L)
  private val activeFetchSeq = AtomicLong(0L)
  private val activeFetchVideoId = AtomicReference<String?>(null)
  private val activeFetchState = AtomicReference<ActiveFetchState?>(null)
  private val activeDownloadProcs = ConcurrentHashMap<String, String>()
  private val cancelledProcessIds = ConcurrentHashMap.newKeySet<String>()
  private val pinnedVideoIds: ConcurrentHashMap.KeySetView<String, Boolean> =
    ConcurrentHashMap.newKeySet<String>()
  private val orbotProxyUrl = AtomicReference<String?>(null)

  @Volatile private var appContext: Context? = null
  @Volatile private var initialized: Boolean = false

  fun attachApplicationContext(context: Context) {
    appContext = context.applicationContext
  }

  /**
   * Synchronizes the user's explicit Orbot Tor SOCKS5h toggle into `yt-dlp`.
   * `--proxy` is passed ONLY when [enabled] is `true`; clearnet YouTube fetches never route
   * over Tor when Orbot is OFF.
   */
  fun setOrbotProxy(enabled: Boolean, host: String = "127.0.0.1", socksPort: Int = 9050) {
    if (!enabled) {
      orbotProxyUrl.set(null)
      return
    }
    val cleanHost = host.trim().ifEmpty { "127.0.0.1" }
    val safeHost = if (safeHostRegex.matches(cleanHost)) cleanHost else "127.0.0.1"
    val safePort = socksPort.coerceIn(1, 65535)
    orbotProxyUrl.set("socks5h://$safeHost:$safePort")
  }

  /**
   * Synchronizes Rust's ref-counted download-pinned YouTube video IDs so speculative browse/preview
   * probes or tab switches never destroy an active download's `yt-dlp` metadata resolve process.
   */
  fun setVideoPinned(videoId: String, pinned: Boolean) {
    val cleanVid = videoId.trim()
    if (cleanVid.isEmpty()) return
    if (pinned) {
      pinnedVideoIds.add(cleanVid)
    } else {
      pinnedVideoIds.remove(cleanVid)
    }
  }

  private fun isStatePinned(state: ActiveFetchState): Boolean =
    state.isDownloadPinned || (state.videoId != null && pinnedVideoIds.contains(state.videoId))

  private fun resolveQuickJsBinary(ctx: Context): File? {
    val nativeDir = ctx.applicationInfo?.nativeLibraryDir ?: return null
    val qjsFile = File(nativeDir, "libqjs.so")
    return qjsFile.takeIf { it.exists() && it.canExecute() }
  }

  private fun resolveYtDlpCacheDir(ctx: Context): File =
    File(ctx.noBackupFilesDir, YTDLP_CACHE_DIR_NAME).apply {
      if (!exists()) {
        mkdirs()
      }
    }

  private fun clearYtDlpCacheDir(ctx: Context) {
    runCatching {
      val dir = File(ctx.noBackupFilesDir, YTDLP_CACHE_DIR_NAME)
      if (dir.exists()) {
        dir.listFiles()?.forEach { child -> child.deleteRecursively() }
      } else {
        dir.mkdirs()
      }
      Log.i(TAG, "Cleared yt-dlp persistent cache dir (${dir.absolutePath})")
    }.onFailure { err ->
      Log.w(TAG, "Failed to clear yt-dlp cache dir: ${err.message}")
    }
  }

  /**
   * Thread-safe lazy background initialization of embedded CPython + `yt-dlp` + QuickJS (`libqjs.so`).
   * Never blocks the main thread; logs the exact `yt-dlp` version and `libqjs.so` path, then
   * schedules a non-blocking STABLE (fallback NIGHTLY) auto-update check at most once every 12h.
   */
  suspend fun ensureInitialized(context: Context): Boolean {
    val ctx = context.applicationContext
    appContext = ctx
    if (initialized) {
      startFreshInstallUpdateIfStale(ctx)
      scheduleBackgroundUpdate(ctx)
      return true
    }
    return withContext(Dispatchers.IO) {
      initMutex.withLock {
        if (initialized) {
          scheduleBackgroundUpdate(ctx)
          return@withLock true
        }
        val ok =
          runCatching {
            YoutubeDL.getInstance().init(ctx)
            resolveYtDlpCacheDir(ctx)
            initialized = true
            val version = runCatching { YoutubeDL.getInstance().version(ctx) }.getOrNull().orEmpty()
            val qjsFile = File(ctx.applicationInfo.nativeLibraryDir, "libqjs.so")
            Log.i(
              TAG,
              "Embedded youtubedl-android initialized (yt-dlp=${version.ifBlank { "unknown" }}, " +
                "qjsExists=${qjsFile.exists()}, qjsExec=${qjsFile.canExecute()}, qjsPath=${qjsFile.absolutePath})",
            )
            true
          }.onFailure { err ->
            Log.e(TAG, "Failed to initialize embedded youtubedl-android: ${err.message}", err)
          }.getOrDefault(false)
        if (ok) {
          startFreshInstallUpdateIfStale(ctx)
          scheduleBackgroundUpdate(ctx)
        }
        ok
      }
    }
  }

  /**
   * Blocking helper strictly for Rust JNI background worker threads (`tokio::task::spawn_blocking`).
   */
  fun ensureInitializedBlocking(context: Context? = appContext): Boolean {
    if (initialized) return true
    val ctx = context ?: appContext ?: return false
    return runBlocking(Dispatchers.IO) { ensureInitialized(ctx) }
  }

  private fun scheduleBackgroundUpdate(ctx: Context) {
    if (!updateScheduled.compareAndSet(false, true)) return
    bgScope.launch {
      delay(BACKGROUND_UPDATE_DELAY_MS)
      runCatching { Process.setThreadPriority(Process.THREAD_PRIORITY_BACKGROUND) }
      runCatching {
        val rustActiveDownloads =
          if (NativeRustBridge.isLoaded) {
            runCatching { NativeRustBridge.safeGetSnapshot().activeDownloads }.getOrDefault(0)
          } else {
            0
          }
        if (
          runningExecutions.get() > 0 ||
            freshUpdate.get()?.isCompleted == false ||
            activeDownloadProcs.isNotEmpty() ||
            activeFetchState.get() != null ||
            rustActiveDownloads > 0
        ) {
          Log.i(TAG, "Skipping background yt-dlp update while download/fetch is active")
          updateScheduled.set(false) // Try again on the next initialization call.
          return@launch
        }
        val stampFile = File(ctx.noBackupFilesDir, UPDATE_STAMP_FILE)
        val nowMs = System.currentTimeMillis()
        val lastMs =
          if (stampFile.isFile) {
            stampFile.readText().trim().toLongOrNull() ?: 0L
          } else {
            0L
          }
        if (nowMs - lastMs < UPDATE_INTERVAL_MS) {
          return@launch
        }
        if (runYoutubeDlSelfUpdate(ctx, reason = "background_12h")) {
          recordUpdateSuccessTimestamp(stampFile, nowMs)
        }
      }.onFailure { err ->
        Log.w(TAG, "Background yt-dlp update skipped: ${err.message}")
      }
    }
  }

  private fun currentYtDlpVersion(ctx: Context): String =
    runCatching { YoutubeDL.getInstance().version(ctx) }.getOrNull()?.trim().orEmpty()

  private fun isStaleVersion(version: String): Boolean {
    val date = ytDlpDateRegex.find(version)?.value ?: return true
    return date < MIN_YTDLP_VERSION
  }

  /** Starts the STABLE update at once for a missing or old `yt-dlp`, even if a fetch is waiting. */
  private fun startFreshInstallUpdateIfStale(ctx: Context) {
    val current = freshUpdate.get()
    if (current != null && !current.isCompleted) return
    if (!isStaleVersion(currentYtDlpVersion(ctx))) return
    val failedAt = lastFreshFailureMs
    if (failedAt != 0L && SystemClock.elapsedRealtime() - failedAt < FRESH_UPDATE_RETRY_MS) return
    val next = CompletableDeferred<Boolean>()
    if (!freshUpdate.compareAndSet(current, next)) return
    bgScope.launch {
      var ok = false
      try {
        ok =
          synchronized(updateLock) {
            runCatching {
                YoutubeDL.getInstance().updateYoutubeDL(ctx, YoutubeDL.UpdateChannel.STABLE)
              }
              .onFailure { Log.w(TAG, "Fresh-install yt-dlp update failed: ${it.message}") }
              .isSuccess
          }
        if (ok) {
          lastFreshFailureMs = 0L
          recordUpdateSuccessTimestamp(
            File(ctx.noBackupFilesDir, UPDATE_STAMP_FILE),
            System.currentTimeMillis(),
          )
          Log.i(TAG, "Fresh-install yt-dlp update done (version=${currentYtDlpVersion(ctx)})")
        } else {
          lastFreshFailureMs = SystemClock.elapsedRealtime()
        }
      } finally {
        next.complete(ok)
      }
    }
  }

  /** Blocks a Rust worker thread for at most [FRESH_UPDATE_TIMEOUT_MS]. */
  private fun awaitFreshInstallUpdate(ctx: Context) {
    startFreshInstallUpdateIfStale(ctx)
    val pending = freshUpdate.get()?.takeIf { !it.isCompleted } ?: return
    val finished = runBlocking { withTimeoutOrNull(FRESH_UPDATE_TIMEOUT_MS) { pending.await() } }
    if (finished == null) {
      Log.w(TAG, "yt-dlp update still running after 15s; continuing with the current version")
    }
  }

  /**
   * One update per app session after a 403 or missing format, using NIGHTLY first. It is not used
   * up while another `yt-dlp` process is running, because updating would replace its files.
   */
  fun ensureUpToDateOn403(context: Context) {
    val ctx = context.applicationContext
    blockedUpdate.get()?.let { existing ->
      runBlocking { withTimeoutOrNull(FRESH_UPDATE_TIMEOUT_MS) { existing.await() } }
      return
    }
    if (runningExecutions.get() > 0 || freshUpdate.get()?.isCompleted == false) return
    val next = CompletableDeferred<Boolean>()
    if (!blockedUpdate.compareAndSet(null, next)) return
    var ok = false
    try {
      ok = runYoutubeDlSelfUpdate(ctx, reason = "blocked_403_or_format")
    } finally {
      next.complete(ok)
    }
  }

  private fun recordUpdateSuccessTimestamp(stampFile: File, nowMs: Long) {
    runCatching {
      stampFile.parentFile?.mkdirs()
      stampFile.writeText(nowMs.toString())
    }
  }

  /**
   * Updates the bundled `yt-dlp` binary via `UpdateChannel.STABLE` (falling back to
   * `UpdateChannel.NIGHTLY` if `STABLE` fails) and logs the exact [YoutubeDL.UpdateStatus] and
   * resulting `yt-dlp` version. Returns `true` if either channel completed without throwing.
   */
  private fun runYoutubeDlSelfUpdate(ctx: Context, reason: String): Boolean =
    synchronized(updateLock) {
      val nightlyResult =
        runCatching {
          YoutubeDL.getInstance().updateYoutubeDL(ctx, YoutubeDL.UpdateChannel.NIGHTLY)
        }
      if (nightlyResult.isSuccess) {
        val status = nightlyResult.getOrNull()
        val ver = runCatching { YoutubeDL.getInstance().version(ctx) }.getOrNull().orEmpty()
        Log.i(
          TAG,
          "yt-dlp NIGHTLY update ($reason) completed: status=$status, version=${ver.ifBlank { "unknown" }}",
        )
        return@synchronized true
      }

      Log.w(
        TAG,
        "yt-dlp NIGHTLY update ($reason) failed (${nightlyResult.exceptionOrNull()?.message}); trying STABLE",
      )
      val stableResult =
        runCatching {
          YoutubeDL.getInstance().updateYoutubeDL(ctx, YoutubeDL.UpdateChannel.STABLE)
        }
      if (stableResult.isSuccess) {
        val status = stableResult.getOrNull()
        val ver = runCatching { YoutubeDL.getInstance().version(ctx) }.getOrNull().orEmpty()
        Log.i(
          TAG,
          "yt-dlp STABLE update ($reason) completed: status=$status, version=${ver.ifBlank { "unknown" }}",
        )
        return@synchronized true
      }

      Log.w(
        TAG,
        "yt-dlp STABLE update ($reason) failed: ${stableResult.exceptionOrNull()?.message}",
      )
      false
    }

  /** Returns a private Netscape cookie file only for a signed-in session, otherwise `null`. */
  fun exportYouTubeCookiesIfLoggedIn(context: Context): File? =
    runCatching {
        synchronized(cookieFileLock) { writeLoginCookieFile(context) }
      }
      .onFailure { Log.w(TAG, "exportYouTubeCookies skipped: ${it.javaClass.simpleName}") }
      .getOrNull()

  private fun parseCookieHeader(raw: String, into: MutableMap<String, String>) {
    raw.split(';').forEach { pair ->
      val idx = pair.indexOf('=')
      if (idx <= 0) return@forEach
      val name = pair.substring(0, idx).trim()
      val value = pair.substring(idx + 1).trim()
      if (name.isNotEmpty() && (name + value).none { it.isISOControl() }) {
        into[name] = value
      }
    }
  }

  private fun writeLoginCookieFile(context: Context): File? {
    val merged = LinkedHashMap<String, String>()
    runCatching {
      val manager = CookieManager.getInstance()
      listOf("https://www.youtube.com", "https://m.youtube.com").forEach { origin ->
        parseCookieHeader(manager.getCookie(origin).orEmpty(), merged)
      }
    }
    if (merged.isEmpty()) {
      parseCookieHeader(BrowserTabManager.getYoutubeSessionSnapshot().third, merged)
    }

    val target = File(context.cacheDir, COOKIES_CACHE_FILE)
    if (merged.keys.none { it in LOGIN_COOKIE_NAMES }) {
      target.delete()
      writtenCookieSignature = 0
      return null
    }
    // yt-dlp saves its cookie jar back to this file, so rewrite only when the WebView's changed.
    val signature = merged.hashCode()
    if (target.isFile && signature == writtenCookieSignature) return target

    val expiresEpoch = (System.currentTimeMillis() / 1000L) + 30L * 24L * 60L * 60L
    val text = StringBuilder("# Netscape HTTP Cookie File\n")
    merged.forEach { (name, value) ->
      val secure =
        if (name.startsWith("__Secure-") || name.startsWith("__Host-")) "TRUE" else "FALSE"
      text.append(".youtube.com\tTRUE\t/\t$secure\t$expiresEpoch\t$name\t$value\n")
    }
    val temp = File.createTempFile("yt_cookies", ".tmp", context.cacheDir)
    Os.chmod(temp.absolutePath, 384) // 0600
    temp.writeText(text.toString())
    if (!temp.renameTo(target)) {
      temp.delete()
      return null
    }
    writtenCookieSignature = signature
    return target
  }

  private fun buildYoutubeExtractorArgs(
    clients: String,
    includePlayerSkip: Boolean,
    loggedIn: Boolean,
  ): String {
    val (rawPot, rawVisitor, _) = BrowserTabManager.getYoutubeSessionSnapshot()
    val pot = rawPot.trim().takeIf { extractorValueRegex.matches(it) }
    val visitor = rawVisitor.trim().takeIf { extractorValueRegex.matches(it) }
    // yt-dlp expects visitor_data only without cookies, and with the webpage request skipped.
    val useVisitor = pot != null && visitor != null && !loggedIn
    val skips = mutableListOf<String>()
    if (useVisitor) {
      skips.add("webpage")
      skips.add("configs")
    }
    if (includePlayerSkip) {
      skips.add("configs")
      skips.add("initial_data")
    }
    return buildString {
      append("youtube:player_client=$clients,$EXCLUDED_CLIENTS;skip=translated_subs")
      if (skips.isNotEmpty()) append(";player_skip=${skips.distinct().joinToString(",")}")
      if (pot != null) append(";po_token=mweb.gvs+$pot")
      if (useVisitor) append(";visitor_data=$visitor")
    }
  }

  /**
   * Cancels any currently running speculative metadata `--dump-single-json` probe unconditionally
   * (e.g. when leaving YouTube, closing the tab, or tapping manual Refresh).
   * Pinned download resolves (`yt_dl_` or IDs in [pinnedVideoIds]) are preserved unless explicitly
   * cancelled via task ID.
   */
  fun cancelActiveFetch() {
    val prev =
      synchronized(fetchSlotLock) {
        val current = activeFetchState.get() ?: return
        if (isStatePinned(current)) return
        activeFetchSeq.incrementAndGet()
        activeFetchVideoId.set(null)
        activeFetchState.set(null)
        current
      }
    destroyProcessSafe(prev.processId)
  }

  /**
   * Cancels an active speculative metadata probe ONLY if it is for a DIFFERENT YouTube [videoId].
   * Never kills an already in-flight fetch for the same video or a pinned download resolve.
   */
  fun cancelActiveFetchIfDifferent(videoId: String?) {
    val cleanVid = videoId?.trim()?.takeIf { it.isNotEmpty() }
    if (cleanVid == null) {
      cancelActiveFetch()
      return
    }
    val prev =
      synchronized(fetchSlotLock) {
        val current = activeFetchState.get() ?: return
        if (isStatePinned(current) || current.videoId == cleanVid) return
        activeFetchSeq.incrementAndGet()
        activeFetchVideoId.set(null)
        activeFetchState.set(null)
        current
      }
    destroyProcessSafe(prev.processId)
  }

  /**
   * Terminates an active `yt-dlp` subprocess by process ID or Rust task ID.
   * Resolves the exact monotonic `dl_<taskId>_<seq>` ID from [activeDownloadProcs] first so
   * task cancellations/deletions always hit the live subprocess.
   */
  fun cancelProcess(processId: String) {
    val cleanId = processId.trim()
    if (cleanId.isEmpty() || !initialized) return
    val taskKey = cleanId.removePrefix("dl_")
    val candidates = linkedSetOf(cleanId)
    if (taskKey.isNotEmpty()) {
      activeDownloadProcs.remove(taskKey)?.let { candidates.add(it) }
      candidates.add(taskKey)
      candidates.add("dl_$taskKey")
    }
    candidates.forEach(::destroyProcessSafe)
  }

  private fun destroyProcessSafe(processId: String) {
    if (processId.isBlank() || !initialized) return
    if (cancelledProcessIds.size > 128) {
      cancelledProcessIds.clear()
    }
    cancelledProcessIds.add(processId)
    runCatching { YoutubeDL.getInstance().destroyProcessById(processId) }
  }

  private fun isCancellationThrowable(processId: String, err: Throwable): Boolean {
    if (cancelledProcessIds.remove(processId)) {
      return true
    }
    var cur: Throwable? = err
    var depth = 0
    while (cur != null && depth < 8) {
      if (
        cur is YoutubeDL.CanceledException ||
          cur is InterruptedException ||
          cur is java.io.InterruptedIOException ||
          cur is kotlinx.coroutines.CancellationException
      ) {
        return true
      }
      val msg = cur.message?.lowercase(Locale.US).orEmpty()
      if (msg.contains("canceled") || msg.contains("cancelled") || msg.contains("interrupted")) {
        return true
      }
      cur = cur.cause
      depth += 1
    }
    return false
  }

  private fun nextUniqueFetchProcessId(requestedId: String?): String {
    val seq = procSeq.incrementAndGet()
    val base = requestedId?.trim().orEmpty().ifEmpty { "yt_fetch" }
    return "${base}_$seq"
  }

  private fun allocateDownloadProcessId(taskKey: String): String {
    val nextId = "dl_${taskKey}_${procSeq.incrementAndGet()}"
    val previousId = activeDownloadProcs.put(taskKey, nextId)
    if (previousId != null && previousId != nextId) {
      destroyProcessSafe(previousId)
    }
    return nextId
  }

  /**
   * Canonicalizes YouTube `watch?v=<id>&list=...` radio/mix URLs down to the single video watch
   * URL so `yt-dlp` never wastes time inspecting mix/radio playlist parameters.
   */
  private fun stripYouTubePlaylistParamIfWatchUrl(cleanUrl: String, videoId: String?): String {
    if (videoId == null) return cleanUrl
    if (
      cleanUrl.contains("/watch?", ignoreCase = true) &&
        cleanUrl.contains("list=", ignoreCase = true)
    ) {
      return "https://www.youtube.com/watch?v=$videoId"
    }
    return cleanUrl
  }

  /**
   * One invocation per call; Rust's ladder picks the [strategy]:
   * 0 = named clients with slim JSON, 1 = default clients, 2 = default clients with a clean cache.
   */
  fun fetchInfoJson(
    url: String,
    processId: String = "yt_fetch",
    strategy: Int = 0,
  ): String {
    val cleanUrl = url.trim()
    if (!isSafeHttpUrl(cleanUrl)) {
      return "__ERR__:Invalid or unsupported YouTube URL"
    }
    val ctx = appContext ?: return "__ERR__:Application context unavailable"
    if (!ensureInitializedBlocking(ctx)) {
      return "__ERR__:Embedded yt-dlp engine unavailable"
    }

    val incomingVideoId = BrowserTabManager.extractYouTubeVideoId(cleanUrl)
    val effectiveUrl = stripYouTubePlaylistParamIfWatchUrl(cleanUrl, incomingVideoId)
    if (incomingVideoId != null || isYouTubeUrl(effectiveUrl)) awaitFreshInstallUpdate(ctx)
    val qjsFile = resolveQuickJsBinary(ctx)
    val isDownloadPinned =
      processId.trim().startsWith("yt_dl_") ||
        (incomingVideoId != null && pinnedVideoIds.contains(incomingVideoId))
    val uniqueProcId = nextUniqueFetchProcessId(processId)

    var mySeq: Long
    var currentState: ActiveFetchState
    var supersededState: ActiveFetchState?
    while (true) {
      var waitForPinned: ActiveFetchState? = null
      var slotAcquired = false
      mySeq = 0L
      supersededState = null
      currentState =
        ActiveFetchState(
          seq = 0L,
          videoId = incomingVideoId,
          processId = uniqueProcId,
          isDownloadPinned = isDownloadPinned,
        )
      synchronized(fetchSlotLock) {
        val existing = activeFetchState.get()
        val existingPinned = existing != null && isStatePinned(existing)
        // Never allow a speculative browse/preview probe to kill an active user-initiated download resolve.
        if (existingPinned && !isDownloadPinned) {
          Log.i(TAG, "Ignoring speculative yt-dlp fetch ($uniqueProcId) while pinned download resolve runs")
          return "__YTDLP_CANCELLED__"
        }
        // Do not kill another pinned download's active yt-dlp resolve; serialize briefly instead.
        if (existingPinned && isDownloadPinned && existing.processId != uniqueProcId) {
          waitForPinned = existing
        } else {
          mySeq = activeFetchSeq.incrementAndGet()
          activeFetchVideoId.set(incomingVideoId)
          currentState =
            ActiveFetchState(
              seq = mySeq,
              videoId = incomingVideoId,
              processId = uniqueProcId,
              isDownloadPinned = isDownloadPinned,
            )
          supersededState =
            if (existing != null && !existingPinned && existing.processId != uniqueProcId) {
              existing
            } else {
              null
            }
          activeFetchState.set(currentState)
          slotAcquired = true
        }
      }
      if (slotAcquired) break
      val target = waitForPinned ?: continue
      val finished = runCatching { target.exitedLatch.await(15_000L, TimeUnit.MILLISECONDS) }.getOrDefault(false)
      if (!finished) {
        return "__ERR__:Timed out waiting for active download resolve"
      }
    }

    if (supersededState != null) {
      destroyProcessSafe(supersededState.processId)
      // Give the killed yt-dlp/CPython process up to 250ms to exit cleanly before spawning the next one.
      runCatching { supersededState.exitedLatch.await(250L, TimeUnit.MILLISECONDS) }
    }

    return try {
      if (mySeq != activeFetchSeq.get()) {
        return "__YTDLP_CANCELLED__"
      }
      if (strategy == 2) {
        clearYtDlpCacheDir(ctx)
      }
      val cacheDir = resolveYtDlpCacheDir(ctx)
      val useNoCacheDir = strategy == 2
      val cookiesFile = exportYouTubeCookiesIfLoggedIn(ctx)
      val isYouTubeTarget = incomingVideoId != null || isYouTubeUrl(effectiveUrl)
      val hasPot = BrowserTabManager.getYoutubeSessionSnapshot().first.isNotBlank()
      val clients =
        when {
          strategy != 0 -> "default"
          hasPot -> POT_CLIENTS
          else -> NO_POT_CLIENTS
        }
      val extractorArgs =
        if (isYouTubeTarget) {
          buildYoutubeExtractorArgs(
            clients = clients,
            includePlayerSkip = strategy == 0,
            loggedIn = cookiesFile != null,
          )
        } else {
          null
        }
      val clientLabel =
        if (isYouTubeTarget) {
          "$clients, hasPot=$hasPot, ytDlpVersion=${currentYtDlpVersion(ctx).ifEmpty { "unknown" }}"
        } else {
          "non_yt"
        }
      if (isYouTubeTarget) Log.i(TAG, "yt-dlp strategy=$strategy clients=$clientLabel")
      if (mySeq != activeFetchSeq.get()) {
        return "__YTDLP_CANCELLED__"
      }

      executeDumpSingleJson(
        cleanUrl = effectiveUrl,
        fetchState = currentState,
        processId = uniqueProcId,
        mySeq = mySeq,
        strategy = strategy,
        clientLabel = clientLabel,
        cacheDir = cacheDir,
        useNoCacheDir = useNoCacheDir,
        qjsFile = qjsFile,
        cookiesFile = cookiesFile,
        extractorArgs = extractorArgs,
      )
    } finally {
      currentState.exitedLatch.countDown()
      synchronized(fetchSlotLock) {
        activeFetchState.compareAndSet(currentState, null)
        if (activeFetchSeq.get() == mySeq) {
          activeFetchVideoId.compareAndSet(incomingVideoId, null)
        }
      }
      cancelledProcessIds.remove(currentState.processId)
      cancelledProcessIds.remove(uniqueProcId)
    }
  }

  private fun extractJsonObjectLine(rawStdout: String): String? {
    if (rawStdout.isBlank()) return null
    rawStdout
      .lineSequence()
      .map { it.trim() }
      .firstOrNull { it.startsWith("{") && it.endsWith("}") }
      ?.let { return it }
    val trimmed = rawStdout.trim()
    return trimmed.takeIf { it.startsWith("{") && it.endsWith("}") }
  }

  private fun isPrintTemplateSyntaxError(errorText: String): Boolean {
    val lower = errorText.lowercase(Locale.US)
    return lower.contains("--print") ||
      lower.contains("unrecognized") ||
      lower.contains("no such option") ||
      lower.contains("output template") ||
      lower.contains("invalid syntax")
  }

  private fun executeMetadataInvocation(
    cleanUrl: String,
    processId: String,
    mySeq: Long,
    strategy: Int,
    clientLabel: String,
    cacheDir: File,
    useNoCacheDir: Boolean,
    qjsFile: File?,
    cookiesFile: File?,
    extractorArgs: String?,
    activeProxy: String?,
    useSlimPrint: Boolean,
    modeLabel: String,
  ): Pair<String, Boolean> {
    val startMs = SystemClock.elapsedRealtime()
    return runCatching {
      val request =
        YoutubeDLRequest(cleanUrl).apply {
          if (useSlimPrint) {
            addOption("--skip-download")
            addOption("--print", SLIM_JSON_PRINT_TEMPLATE)
          } else {
            addOption("--dump-single-json")
            addOption("--skip-download")
          }
          addOption("--no-playlist")
          addOption("--ignore-config")
          addOption("--no-check-formats")
          addOption("--no-warnings")
          addOption("--no-write-subs")
          addOption("--no-write-auto-subs")
          addOption("--no-write-thumbnail")
          addOption("--no-write-comments")
          addOption("--socket-timeout", "10")
          addOption("--retries", "1")
          if (useNoCacheDir) {
            addOption("--no-cache-dir")
          } else {
            addOption("--cache-dir", cacheDir.absolutePath)
          }
          if (qjsFile != null) {
            addOption("--js-runtimes", "quickjs:${qjsFile.absolutePath}")
          }
          if (!extractorArgs.isNullOrBlank()) {
            addOption("--extractor-args", extractorArgs)
          }
          if (!activeProxy.isNullOrBlank()) {
            addOption("--proxy", activeProxy)
          }
          if (cookiesFile != null && cookiesFile.isFile) {
            addOption("--cookies", cookiesFile.absolutePath)
          }
        }
      if (mySeq != activeFetchSeq.get()) {
        return "__YTDLP_CANCELLED__" to false
      }
      runningExecutions.incrementAndGet()
      val response =
        try {
          YoutubeDL.getInstance().execute(request, processId)
        } finally {
          runningExecutions.decrementAndGet()
        }
      val rawOut = response.out.orEmpty()
      val elapsedMs = (SystemClock.elapsedRealtime() - startMs).coerceAtLeast(0L)
      val superseded = mySeq != activeFetchSeq.get()
      if (superseded) {
        cancelledProcessIds.remove(processId)
        Log.i(TAG, "yt-dlp strategy=$strategy ($modeLabel) superseded in ${elapsedMs}ms for $cleanUrl")
        return "__YTDLP_CANCELLED__" to false
      }
      val jsonLine = extractJsonObjectLine(rawOut)
      if (!jsonLine.isNullOrEmpty()) {
        Log.i(
          TAG,
          "yt-dlp strategy=$strategy finished in ${elapsedMs}ms (mode=$modeLabel, client=$clientLabel, bytes=${jsonLine.length}) for $cleanUrl",
        )
        jsonLine to false
      } else {
        val rawErr = response.err.orEmpty()
        val lowerErr = rawErr.lowercase(Locale.US)
        if (
          cancelledProcessIds.remove(processId) ||
            lowerErr.contains("canceled") ||
            lowerErr.contains("cancelled") ||
            lowerErr.contains("interrupted")
        ) {
          Log.i(TAG, "yt-dlp strategy=$strategy ($modeLabel) cancelled in ${elapsedMs}ms for $cleanUrl")
          "__YTDLP_CANCELLED__" to false
        } else {
          val errDetail = extractYtDlpErrorSummary(rawErr)
          val shouldRetryWithDumpJson =
            useSlimPrint &&
              (rawOut.isBlank() || !rawOut.trim().startsWith("{")) &&
              (errDetail.isEmpty() || isPrintTemplateSyntaxError(rawErr))
          val fallbackReason =
            when {
              errDetail.isNotEmpty() -> errDetail
              rawOut.isBlank() -> "yt-dlp returned empty JSON output"
              else -> "yt-dlp returned non-JSON stdout"
            }
          Log.w(
            TAG,
            "yt-dlp strategy=$strategy ($modeLabel) produced no JSON in ${elapsedMs}ms " +
              "(proxy=${activeProxy ?: "direct"}, retryDumpJson=$shouldRetryWithDumpJson, stdoutLen=${rawOut.length}) for $cleanUrl: $fallbackReason",
          )
          "__ERR__:$fallbackReason" to shouldRetryWithDumpJson
        }
      }
    }.getOrElse { err ->
      val elapsedMs = (SystemClock.elapsedRealtime() - startMs).coerceAtLeast(0L)
      val superseded = mySeq != activeFetchSeq.get()
      if (superseded || isCancellationThrowable(processId, err)) {
        cancelledProcessIds.remove(processId)
        Log.i(TAG, "yt-dlp strategy=$strategy ($modeLabel) cancelled in ${elapsedMs}ms for $cleanUrl")
        "__YTDLP_CANCELLED__" to false
      } else {
        val shortErr = extractYtDlpErrorSummary(err.message)
        val shouldRetryWithDumpJson = useSlimPrint && isPrintTemplateSyntaxError(err.message.orEmpty())
        Log.w(
          TAG,
          "yt-dlp strategy=$strategy ($modeLabel) failed in ${elapsedMs}ms " +
            "(proxy=${activeProxy ?: "direct"}, retryDumpJson=$shouldRetryWithDumpJson) for $cleanUrl: $shortErr",
        )
        "__ERR__:${shortErr.ifEmpty { "yt-dlp metadata extraction failed" }}" to shouldRetryWithDumpJson
      }
    }
  }

  private fun executeDumpSingleJson(
    cleanUrl: String,
    fetchState: ActiveFetchState,
    processId: String,
    mySeq: Long,
    strategy: Int,
    clientLabel: String,
    cacheDir: File,
    useNoCacheDir: Boolean,
    qjsFile: File?,
    cookiesFile: File?,
    extractorArgs: String?,
  ): String {
    val activeProxy = resolveProxyForUrl(cleanUrl = cleanUrl, forceDirect = false)

    val useSlimPrint = strategy == 0
    val (firstResult, shouldRetryWithDumpJson) =
      executeMetadataInvocation(
        cleanUrl = cleanUrl,
        processId = processId,
        mySeq = mySeq,
        strategy = strategy,
        clientLabel = clientLabel,
        cacheDir = cacheDir,
        useNoCacheDir = useNoCacheDir,
        qjsFile = qjsFile,
        cookiesFile = cookiesFile,
        extractorArgs = extractorArgs,
        activeProxy = activeProxy,
        useSlimPrint = useSlimPrint,
        modeLabel = if (useSlimPrint) "print_slim" else "dump_single_json",
      )
    if (
      activeProxy != null &&
      !isOnionUrl(cleanUrl) &&
      firstResult.startsWith("__ERR__:") &&
      isProxyOrBotBlockError(firstResult) &&
      mySeq == activeFetchSeq.get()
    ) {
      val directProcId = "${processId}_direct"
      synchronized(fetchSlotLock) {
        if (mySeq != activeFetchSeq.get()) {
          return "__YTDLP_CANCELLED__"
        }
        fetchState.processId = directProcId
      }
      Log.i(
        TAG,
        "Retrying yt-dlp strategy=$strategy directly without --proxy after Tor/proxy block for $cleanUrl",
      )
      val (directResult, directRetryDump) =
        executeMetadataInvocation(
          cleanUrl = cleanUrl,
          processId = directProcId,
          mySeq = mySeq,
          strategy = strategy,
          clientLabel = clientLabel,
          cacheDir = cacheDir,
          useNoCacheDir = useNoCacheDir,
          qjsFile = qjsFile,
          cookiesFile = cookiesFile,
          extractorArgs = extractorArgs,
          activeProxy = null,
          useSlimPrint = useSlimPrint,
          modeLabel = if (useSlimPrint) "print_slim_direct" else "dump_single_json_direct",
        )
      if (!directRetryDump || mySeq != activeFetchSeq.get()) {
        return directResult
      }
      val directDumpProcId = "${directProcId}_j"
      synchronized(fetchSlotLock) {
        if (mySeq != activeFetchSeq.get()) {
          return "__YTDLP_CANCELLED__"
        }
        fetchState.processId = directDumpProcId
      }
      val (directDumpResult, _) =
        executeMetadataInvocation(
          cleanUrl = cleanUrl,
          processId = directDumpProcId,
          mySeq = mySeq,
          strategy = strategy,
          clientLabel = clientLabel,
          cacheDir = cacheDir,
          useNoCacheDir = useNoCacheDir,
          qjsFile = qjsFile,
          cookiesFile = cookiesFile,
          extractorArgs = extractorArgs,
          activeProxy = null,
          useSlimPrint = false,
          modeLabel = "dump_single_json_direct_fallback",
        )
      return directDumpResult
    }
    if (!shouldRetryWithDumpJson || mySeq != activeFetchSeq.get()) {
      return firstResult
    }

    val fallbackProcId = "${processId}_j"
    synchronized(fetchSlotLock) {
      if (mySeq != activeFetchSeq.get()) {
        return "__YTDLP_CANCELLED__"
      }
      fetchState.processId = fallbackProcId
    }
    Log.i(TAG, "Retrying yt-dlp strategy=$strategy with --dump-single-json fallback for $cleanUrl")
    val (retryResult, _) =
      executeMetadataInvocation(
        cleanUrl = cleanUrl,
        processId = fallbackProcId,
        mySeq = mySeq,
        strategy = strategy,
        clientLabel = clientLabel,
        cacheDir = cacheDir,
        useNoCacheDir = useNoCacheDir,
        qjsFile = qjsFile,
        cookiesFile = cookiesFile,
        extractorArgs = extractorArgs,
        activeProxy = activeProxy,
        useSlimPrint = false,
        modeLabel = "dump_single_json_fallback",
      )
    return retryResult
  }

  /**
   * Downloads ONE video or audio track when Rust's direct engine cannot. YouTube URLs get the
   * requested format, then a resolution-preserving retry, then a broad last resort.
   */
  fun downloadTrackFallback(
    taskId: String,
    webpageUrl: String,
    formatId: String,
    outputPartPath: String,
    isAudio: Boolean,
    headers: Map<String, String> = emptyMap(),
  ): Boolean {
    val cleanTaskId = taskId.trim()
    val cleanUrl = webpageUrl.trim()
    val cleanFormat = formatId.trim()
    val cleanOutput = outputPartPath.trim()
    if (
      cleanTaskId.isEmpty() ||
        !isSafeHttpUrl(cleanUrl) ||
        cleanOutput.isEmpty() ||
        cleanOutput.startsWith("-")
    ) {
      Log.w(TAG, "Rejected invalid yt-dlp fallback arguments for task=$cleanTaskId")
      return false
    }
    if (!validFormatIdRegex.matches(cleanFormat) || cleanFormat.startsWith("-") || cleanFormat.contains('+')) {
      Log.w(TAG, "Rejected invalid single-track yt-dlp formatId='$cleanFormat' for task=$cleanTaskId")
      return false
    }
    val ctx = appContext ?: return false
    if (!ensureInitializedBlocking(ctx)) {
      return false
    }

    val taskKey = cleanTaskId.removePrefix("dl_").ifEmpty { cleanTaskId }
    val outFile = File(cleanOutput)
    val qjsFile = resolveQuickJsBinary(ctx)
    val sanitizedHeaders = sanitizeForwardHeaders(headers)
    val incomingVideoId = BrowserTabManager.extractYouTubeVideoId(cleanUrl)
    val effectiveUrl = stripYouTubePlaylistParamIfWatchUrl(cleanUrl, incomingVideoId)
    val isYouTubeTarget = incomingVideoId != null || isYouTubeUrl(effectiveUrl)

    // Each process ID is registered before any waiting, so cancelProcess() can stop a task that
    // has not spawned its next yt-dlp process yet.
    fun attempt(
      processId: String,
      selector: String,
      clients: String,
      proxy: String?,
    ): TrackAttemptResult {
      if (cancelledProcessIds.remove(processId)) {
        activeDownloadProcs.remove(taskKey, processId)
        return TrackAttemptResult(succeeded = false, cancelled = true)
      }
      val cookiesFile = exportYouTubeCookiesIfLoggedIn(ctx)
      Log.i(
        TAG,
        "yt-dlp track attempt (task=$cleanTaskId, selector=$selector, " +
          "clients=${if (isYouTubeTarget) clients else "non_yt"}, proxy=${proxy ?: "direct"})",
      )
      return executeDownloadTrackAttempt(
        cleanTaskId = cleanTaskId,
        taskKey = taskKey,
        processId = processId,
        cleanUrl = effectiveUrl,
        formatSelector = selector,
        outFile = outFile,
        cacheDir = resolveYtDlpCacheDir(ctx),
        qjsFile = qjsFile,
        cookiesFile = cookiesFile,
        extractorArgs =
          if (isYouTubeTarget) {
            buildYoutubeExtractorArgs(
              clients = clients,
              includePlayerSkip = false,
              loggedIn = cookiesFile != null,
            )
          } else {
            null
          },
        activeProxy = proxy,
        isAudio = isAudio,
        headers = sanitizedHeaders,
      )
    }

    fun isFinal(result: TrackAttemptResult): Boolean =
      result.succeeded ||
        result.cancelled ||
        result.errorText.contains("unsupported url", ignoreCase = true)

    val firstId = allocateDownloadProcessId(taskKey)
    if (isYouTubeTarget) awaitFreshInstallUpdate(ctx)
    val initialProxy = resolveProxyForUrl(cleanUrl = effectiveUrl, forceDirect = false)
    var result = attempt(firstId, cleanFormat, POT_CLIENTS, initialProxy)
    if (isFinal(result)) return result.succeeded

    // If a non-YouTube clearnet URL used Orbot and hit a 403/bot/proxy block, retry directly.
    if (
      initialProxy != null &&
        !isOnionUrl(effectiveUrl) &&
        isProxyOrBotBlockError(result.errorText)
    ) {
      result = attempt(allocateDownloadProcessId(taskKey), cleanFormat, POT_CLIENTS, null)
      if (isFinal(result)) return result.succeeded
    }

    if (isCacheInvalidationError(result.errorText)) {
      clearYtDlpCacheDir(ctx)
    }
    val retryProxy =
      resolveProxyForUrl(cleanUrl = effectiveUrl, forceDirect = !isOnionUrl(effectiveUrl))

    val secondId = allocateDownloadProcessId(taskKey)
    if (isYouTubeTarget && isBlockedOrMissingFormat(result.errorText)) {
      ensureUpToDateOn403(ctx)
    }
    val retrySelector =
      if (isAudio) {
        "bestaudio[ext=m4a]/bestaudio[protocol^=m3u8]/bestaudio/ba"
      } else {
        buildRetryVideoSelector(cleanFormat)
      }
    result = attempt(secondId, retrySelector, RETRY_CLIENTS, retryProxy)
    if (isFinal(result)) return result.succeeded

    // Audio stays audio-first; video tries an adaptive stream before any lower muxed file.
    val lastSelector =
      if (isAudio) {
        "bestaudio[ext=m4a]/bestaudio/best/b"
      } else {
        "bestvideo[height<=${maxHeightFor(cleanFormat)}]/best[height<=2160]/" +
          "bestvideo[height<=1080]/best/b"
      }
    return attempt(
        allocateDownloadProcessId(taskKey),
        lastSelector,
        LAST_RESORT_CLIENTS,
        retryProxy,
      )
      .succeeded
  }

  private fun executeDownloadTrackAttempt(
    cleanTaskId: String,
    taskKey: String,
    processId: String,
    cleanUrl: String,
    formatSelector: String,
    outFile: File,
    cacheDir: File,
    qjsFile: File?,
    cookiesFile: File?,
    extractorArgs: String?,
    activeProxy: String?,
    isAudio: Boolean,
    headers: Map<String, String>,
  ): TrackAttemptResult {
    return try {
      runCatching {
        outFile.parentFile?.mkdirs()
        if (outFile.exists()) {
          outFile.delete()
        }

        val request =
          YoutubeDLRequest(cleanUrl).apply {
            addOption("-f", formatSelector)
            // -o is a template, so a literal percent sign in the staging path must be doubled.
            addOption("-o", outFile.absolutePath.replace("%", "%%"))
            addOption("--no-playlist")
            addOption("--ignore-config")
            addOption("--no-part")
            addOption("--force-overwrites")
            addOption("--no-mtime")
            addOption("--no-warnings")
            addOption("--no-write-subs")
            addOption("--no-write-auto-subs")
            addOption("--no-write-thumbnail")
            addOption("--no-write-comments")
            addOption("--socket-timeout", "15")
            addOption("--retries", "3")
            addOption("--fragment-retries", "5")
            addOption("--cache-dir", cacheDir.absolutePath)
            addOption("--newline")
            addOption("--concurrent-fragments", "4")
            headers.forEach { (name, value) ->
              addOption("--add-header", "$name:$value")
            }
            if (qjsFile != null) {
              addOption("--js-runtimes", "quickjs:${qjsFile.absolutePath}")
            }
            if (!extractorArgs.isNullOrBlank()) {
              addOption("--extractor-args", extractorArgs)
            }
            if (!activeProxy.isNullOrBlank()) {
              addOption("--proxy", activeProxy)
            }
            if (cookiesFile != null && cookiesFile.isFile) {
              addOption("--cookies", cookiesFile.absolutePath)
            }
          }

        var lastEmitMs = 0L
        var lastDownloadedBytes = 0L
        var knownTotalBytes = 0L

        runningExecutions.incrementAndGet()
        val response =
          try {
            YoutubeDL.getInstance().execute(request, processId) { progress, _, line ->
              val parsedLineTotal = parseTotalBytesFromProgressLine(line)
              if (parsedLineTotal > knownTotalBytes) {
                knownTotalBytes = parsedLineTotal
              }

              val now = SystemClock.elapsedRealtime()
              if (now - lastEmitMs >= PROGRESS_EMIT_INTERVAL_MS) {
                lastEmitMs = now
                val diskBytes = if (outFile.exists()) outFile.length() else 0L
                val pctBytes =
                  if (progress > 0f && progress <= 100f && knownTotalBytes > 0L) {
                    ((knownTotalBytes.toDouble() * (progress.toDouble() / 100.0)).toLong())
                      .coerceIn(0L, knownTotalBytes)
                  } else {
                    0L
                  }
                val currentBytes = maxOf(lastDownloadedBytes, diskBytes, pctBytes)
                lastDownloadedBytes = currentBytes

                val totalEstimate =
                  when {
                    knownTotalBytes > 0L -> maxOf(knownTotalBytes, currentBytes)
                    progress > 0.5f && progress <= 100f && currentBytes > 0L ->
                      ((currentBytes.toDouble() / (progress.toDouble() / 100.0)).toLong())
                        .coerceAtLeast(currentBytes)
                    else -> 0L
                  }
                NativeRustBridge.safeUpdateExternalTaskProgress(
                  taskId = cleanTaskId,
                  downloadedBytes = currentBytes,
                  totalBytes = totalEstimate,
                )
              }
            }
          } finally {
            runningExecutions.decrementAndGet()
          }

        if (response.exitCode == 0 && outFile.exists() && outFile.length() > 0L) {
          val finalSize = outFile.length()
          NativeRustBridge.safeUpdateExternalTaskProgress(
            taskId = cleanTaskId,
            downloadedBytes = finalSize,
            totalBytes = finalSize,
          )
          Log.i(
            TAG,
            "yt-dlp track fallback succeeded (task=$cleanTaskId, format=$formatSelector, audio=$isAudio, bytes=$finalSize)",
          )
          TrackAttemptResult(succeeded = true)
        } else {
          val rawErr = response.err.orEmpty()
          val lowerErr = rawErr.lowercase(Locale.US)
          val wasCancelled =
            cancelledProcessIds.remove(processId) ||
              lowerErr.contains("canceled") ||
              lowerErr.contains("cancelled") ||
              lowerErr.contains("interrupted")
          if (wasCancelled) {
            Log.i(
              TAG,
              "yt-dlp track fallback cancelled (task=$cleanTaskId, format=$formatSelector)",
            )
            TrackAttemptResult(succeeded = false, cancelled = true)
          } else {
            val errDetail = extractYtDlpErrorSummary(rawErr)
            Log.w(
              TAG,
              "yt-dlp track fallback exited code=${response.exitCode} (task=$cleanTaskId, format=$formatSelector, proxy=${activeProxy ?: "direct"}): $errDetail",
            )
            TrackAttemptResult(succeeded = false, errorText = errDetail)
          }
        }
      }.getOrElse { err ->
        if (isCancellationThrowable(processId, err)) {
          cancelledProcessIds.remove(processId)
          Log.i(
            TAG,
            "yt-dlp track fallback cancelled (task=$cleanTaskId, format=$formatSelector)",
          )
          TrackAttemptResult(succeeded = false, cancelled = true)
        } else {
          val errMsg = extractYtDlpErrorSummary(err.message)
          Log.w(
            TAG,
            "yt-dlp track fallback failed (task=$cleanTaskId, format=$formatSelector, proxy=${activeProxy ?: "direct"}): $errMsg",
          )
          TrackAttemptResult(succeeded = false, errorText = errMsg)
        }
      }
    } finally {
      activeDownloadProcs.remove(taskKey, processId)
      cancelledProcessIds.remove(processId)
    }
  }

  private fun isAuthOrBotError(errorText: String): Boolean {
    val lower = errorText.lowercase(Locale.US)
    return lower.contains("sign in to confirm") ||
      lower.contains("confirm you") ||
      lower.contains("cookies") ||
      lower.contains("age-restricted") ||
      lower.contains("confirm your age") ||
      lower.contains("login_required") ||
      lower.contains("not a bot")
  }

  private fun isCacheInvalidationError(errorText: String): Boolean {
    val lower = errorText.lowercase(Locale.US)
    return lower.contains("no player url available") ||
      lower.contains("signature extraction failed") ||
      lower.contains("nsig extraction failed") ||
      lower.contains("page needs to be reloaded")
  }

  private fun isProxyOrBotBlockError(errorText: String): Boolean {
    val lower = errorText.lowercase(Locale.US)
    return isAuthOrBotError(errorText) ||
      lower.contains("403") ||
      lower.contains("forbidden") ||
      lower.contains("proxy") ||
      lower.contains("socks") ||
      lower.contains("connection refused") ||
      lower.contains("timed out")
  }

  private fun isBlockedOrMissingFormat(errorText: String): Boolean {
    val lower = errorText.lowercase(Locale.US)
    return lower.contains("403") || lower.contains("requested format is not available")
  }

  private fun maxHeightFor(formatId: String): Int {
    val itag = formatId.trim().substringBefore('-')
    return when (itag) {
      in VIDEO_4K_ITAGS -> 2160
      in VIDEO_2K_ITAGS -> 1440
      else -> 1080
    }
  }

  private fun buildRetryVideoSelector(origFormat: String): String {
    val cap = maxHeightFor(origFormat)
    return "bestvideo[height<=$cap][ext=mp4]/bestvideo[height<=$cap]/bestvideo/bv"
  }

  private fun resolveProxyForUrl(cleanUrl: String, forceDirect: Boolean): String? {
    if (forceDirect) return null
    val isOnion = isOnionUrl(cleanUrl)
    // Never trap clearnet YouTube behind a bot-blocked Tor exit node enabled for `.onion` tasks.
    if (!isOnion && isYouTubeUrl(cleanUrl)) {
      return null
    }
    val configuredProxy = orbotProxyUrl.get()
    if (configuredProxy.isNullOrBlank()) {
      return null
    }
    return if (NativeRustBridge.safeIsOrbotReachable()) {
      configuredProxy
    } else {
      orbotProxyUrl.compareAndSet(configuredProxy, null)
      Log.i(TAG, "Skipping yt-dlp --proxy because Orbot is not reachable")
      null
    }
  }

  private fun isOnionUrl(raw: String): Boolean {
    val host =
      runCatching { Uri.parse(raw.trim()).host?.trimEnd('.')?.lowercase(Locale.US) }
        .getOrNull()
        .orEmpty()
    return host == "onion" || host.endsWith(".onion")
  }

  private fun extractYtDlpErrorSummary(rawErr: String?): String {
    if (rawErr.isNullOrBlank()) return ""
    val lines =
      rawErr
        .lineSequence()
        .map { it.trim() }
        .filter { it.isNotEmpty() }
        .toList()
    if (lines.isEmpty()) return ""
    val errorLines =
      lines
        .filter { it.contains("ERROR:", ignoreCase = true) }
        .map { it.substringBefore("; please report this issue").trim() }
        .filter { it.isNotEmpty() }
        .take(3)
    val chosen =
      if (errorLines.isNotEmpty()) {
        errorLines
      } else {
        val nonDeprecated =
          lines.filterNot { it.contains("Deprecated Feature", ignoreCase = true) }
        val pool = if (nonDeprecated.isNotEmpty()) nonDeprecated else lines
        pool.takeLast(3).map { it.substringBefore("; please report this issue").trim() }
      }
    return chosen.joinToString(" | ").take(MAX_ERROR_SUMMARY_CHARS)
  }

  private fun parseTotalBytesFromProgressLine(line: String?): Long {
    if (line.isNullOrBlank()) return 0L
    val match = totalSizeRegex.find(line) ?: return 0L
    val value = match.groupValues.getOrNull(1)?.toDoubleOrNull() ?: return 0L
    val unit = match.groupValues.getOrNull(2)?.lowercase(Locale.US) ?: return 0L
    val multiplier =
      when (unit) {
        "b" -> 1.0
        "kb" -> 1_000.0
        "kib" -> 1_024.0
        "mb" -> 1_000_000.0
        "mib" -> 1_048_576.0
        "gb" -> 1_000_000_000.0
        "gib" -> 1_073_741_824.0
        "tb" -> 1_000_000_000_000.0
        "tib" -> 1_099_511_627_776.0
        else -> return 0L
      }
    return (value * multiplier).toLong().coerceAtLeast(0L)
  }

  private fun isYouTubeUrl(raw: String): Boolean {
    if (BrowserTabManager.extractYouTubeVideoId(raw) != null) return true
    val host =
      runCatching { Uri.parse(raw.trim()).host?.trimEnd('.')?.lowercase(Locale.US) }
        .getOrNull()
        .orEmpty()
    return host == "youtube.com" ||
      host.endsWith(".youtube.com") ||
      host == "youtu.be" ||
      host.endsWith(".youtu.be") ||
      host == "youtube-nocookie.com" ||
      host.endsWith(".youtube-nocookie.com")
  }

  private fun sanitizeForwardHeaders(rawHeaders: Map<String, String>): Map<String, String> {
    if (rawHeaders.isEmpty()) return emptyMap()
    val out = LinkedHashMap<String, String>(3)
    rawHeaders.forEach { (rawKey, rawVal) ->
      val keyLower = rawKey.trim().lowercase(Locale.US)
      if (keyLower !in ALLOWED_FORWARD_HEADERS) return@forEach
      val cleanVal = rawVal.trim()
      if (
        cleanVal.isEmpty() ||
          cleanVal.length > 2048 ||
          cleanVal.any { it == '\r' || it == '\n' || it.isISOControl() }
      ) {
        return@forEach
      }
      val canonicalName =
        when (keyLower) {
          "referer" -> "Referer"
          "user-agent" -> "User-Agent"
          "origin" -> "Origin"
          else -> return@forEach
        }
      out[canonicalName] = cleanVal
    }
    return out
  }

  private fun isSafeHttpUrl(raw: String): Boolean {
    val trimmed = raw.trim()
    if (trimmed.isEmpty() || trimmed.startsWith("-")) return false
    if (trimmed.any { it.isISOControl() || it.isWhitespace() }) return false
    val lower = trimmed.lowercase(Locale.US)
    return lower.startsWith("https://") || lower.startsWith("http://")
  }
}

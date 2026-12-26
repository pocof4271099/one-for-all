package com.oneforall.oneforall.ui.browser

import android.annotation.SuppressLint
import android.content.Context
import android.graphics.Bitmap
import android.net.Uri
import android.os.Handler
import android.os.Looper
import android.os.Message
import android.os.SystemClock
import android.util.Base64
import android.util.Log
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.PermissionRequest
import android.webkit.URLUtil
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import androidx.annotation.Keep
import androidx.webkit.ProxyConfig
import androidx.webkit.ProxyController
import androidx.webkit.ServiceWorkerClientCompat
import androidx.webkit.ServiceWorkerControllerCompat
import androidx.webkit.WebSettingsCompat
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.oneforall.oneforall.OneForAllApp
import com.oneforall.oneforall.nativebridge.AppSettingsDto
import com.oneforall.oneforall.nativebridge.MediaFetchResultDto
import com.oneforall.oneforall.nativebridge.NativeRustBridge
import com.oneforall.oneforall.nativebridge.SniffedMediaInputDto
import java.io.ByteArrayInputStream
import java.io.File
import java.io.FileOutputStream
import java.net.URI
import java.net.URLEncoder
import java.util.Collections
import java.util.Locale
import java.util.UUID
import java.util.WeakHashMap
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CopyOnWriteArrayList
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicLong
import java.util.concurrent.atomic.AtomicReference
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.channels.BufferOverflow
import kotlinx.coroutines.flow.MutableSharedFlow
import kotlinx.coroutines.flow.MutableStateFlow
import kotlinx.coroutines.flow.SharedFlow
import kotlinx.coroutines.flow.StateFlow
import kotlinx.coroutines.flow.asSharedFlow
import kotlinx.coroutines.flow.asStateFlow
import kotlinx.coroutines.launch
import org.json.JSONObject

data class BrowserTabState(
  val id: String,
  val title: String = "New Tab",
  val url: String = "",
  val isHomePage: Boolean = true,
  val isLoading: Boolean = false,
  val progress: Int = 0,
  val canGoBack: Boolean = false,
  val canGoForward: Boolean = false,
  val isAtTop: Boolean = true,
  val blockedCount: Int = 0,
  val sniffedMediaCount: Int = 0,
  val sniffedRevision: Int = 0,
  val youtubeVideoId: String? = null,
  val detectedDownloadUrl: String? = null,
  val detectedDownloadFileName: String? = null,
  val detectedDownloadMimeType: String? = null,
  val detectedDownloadContentLength: Long = 0L,
  val detectedDownloadHeaders: Map<String, String> = emptyMap(),
)

data class BrowserTabsUiState(
  val initialized: Boolean = false,
  val tabs: List<BrowserTabState> = emptyList(),
  val activeTabId: String? = null,
) {
  val activeTab: BrowserTabState?
    get() = tabs.firstOrNull { it.id == activeTabId } ?: tabs.firstOrNull()
}

data class YouTubePlayerCapture(
  val videoId: String,
  val webpageUrl: String,
  val playerResponseJson: String,
  val ingestedPreview: MediaFetchResultDto? = null,
)

data class SniffedBrowserAsset(
  val url: String,
  val referer: String,
  val userAgent: String,
  val mimeHint: String? = null,
  val filenameHint: String? = null,
  val timestampMs: Long = 0L,
)

interface BrowserHostCallbacks {
  fun onDownloadRequested(url: String, fileName: String?, headers: Map<String, String>)
  fun onWebViewDownloadTriggered(
    url: String,
    fileName: String?,
    headers: Map<String, String>,
    mimeType: String?,
    contentLength: Long,
  ) = onDownloadRequested(url, fileName, headers)
  fun onBlobSaved(fileName: String, fullPath: String)
  fun onOnionBlockedNeedsOrbot()
  fun onFileChooserRequested(
    callback: ValueCallback<Array<Uri>>,
    params: WebChromeClient.FileChooserParams,
  )
}

/**
 * Thin [WebView] subclass tracking exact top-of-page scroll state for zero-false-positive
 * pull-to-refresh gestures, including pages with inner scrollable feed containers.
 */
class OneForAllWebView(context: Context) : WebView(context) {
  @Volatile var pageScrollTopZero: Boolean = true
  @Volatile private var touchStartedAtTop: Boolean = false

  fun canStartPullRefreshNow(): Boolean =
    scrollY == 0 && !canScrollVertically(-1) && pageScrollTopZero

  fun beginTouchGesture(atTop: Boolean) {
    touchStartedAtTop = atTop && canStartPullRefreshNow()
  }

  fun cancelPullRefreshGesture() {
    touchStartedAtTop = false
  }

  fun resetScrollTopState() {
    pageScrollTopZero = true
    touchStartedAtTop = false
  }

  fun isReadyForPullRefresh(): Boolean =
    touchStartedAtTop && scrollY == 0 && !canScrollVertically(-1) && pageScrollTopZero

  override fun dispatchTouchEvent(ev: MotionEvent): Boolean {
    when (ev.actionMasked) {
      MotionEvent.ACTION_MOVE -> {
        if (scrollY > 0 || canScrollVertically(-1) || !pageScrollTopZero) {
          touchStartedAtTop = false
        }
      }
      MotionEvent.ACTION_UP,
      MotionEvent.ACTION_CANCEL -> {
        touchStartedAtTop = false
      }
    }
    return super.dispatchTouchEvent(ev)
  }
}

/**
 * Lightweight lazy-initialized multi-tab Blink + V8 WebView manager.
 *
 * Cold-start & performance invariants:
 * - ZERO `WebView`, `CookieManager`, or `ProxyController` calls happen during construction;
 *   browser internals initialize strictly on the first call to [ensureInitialized].
 * - Zero XHR/fetch monkey-patching, zero Play-Integrity interception, and zero InnerTube JS
 *   hooks: YouTube loads and plays at 100% native WebView speed while a minimal SPA URL observer
 *   (`onPageFinished` + `doUpdateVisitedHistory` + `history.pushState`/`yt-navigate-finish`)
 *   emits [currentYouTubeUrl] and [currentYouTubeVideoId] cleanly to [OneForAllViewModel].
 * - Brave `adblock-rust` network request blocking & cosmetic rules run natively in Rust.
 * - Blocks unprompted JS popup windows so ad-heavy pages never leak WebViews or GPU Surfaces.
 */
class BrowserTabManager {
  private val mainHandler by lazy { Handler(Looper.getMainLooper()) }
  private val ioScope = CoroutineScope(SupervisorJob() + Dispatchers.IO)

  private val proxyLock = Any()
  private var proxyExecutor: ExecutorService? = null
  private var lastAppliedOrbotEnabled: Boolean? = null
  private var lastAppliedHost: String = ""
  private var lastAppliedPort: Int = 0
  private var lastAppliedHttpPort: Int = 0

  private val _state = MutableStateFlow(BrowserTabsUiState())
  val state: StateFlow<BrowserTabsUiState> = _state.asStateFlow()

  private val _currentYouTubeUrl = MutableStateFlow<String?>(null)
  val currentYouTubeUrl: StateFlow<String?> = _currentYouTubeUrl.asStateFlow()

  private val _currentYouTubeVideoId = MutableStateFlow<String?>(null)
  val currentYouTubeVideoId: StateFlow<String?> = _currentYouTubeVideoId.asStateFlow()

  private val _youtubePlayerCaptures =
    MutableSharedFlow<YouTubePlayerCapture>(
      replay = 1,
      extraBufferCapacity = 8,
      onBufferOverflow = BufferOverflow.DROP_OLDEST,
    )
  val youtubePlayerCaptures: SharedFlow<YouTubePlayerCapture> = _youtubePlayerCaptures.asSharedFlow()

  private data class SessionDispatchKey(
    val videoId: String,
    val visitorData: String,
    val poToken: String,
    val cookiesHash: Int,
  )

  private val webViews = LinkedHashMap<String, OneForAllWebView>()
  private val sniffedLock = Any()
  private val sniffedEntriesByTab =
    LinkedHashMap<String, LinkedHashMap<String, SniffedMediaInputDto>>()
  private val sniffedTotalBytesByTab = LinkedHashMap<String, LinkedHashMap<String, Long>>()
  private val sniffedAssetsByTab =
    ConcurrentHashMap<String, CopyOnWriteArrayList<SniffedBrowserAsset>>()
  private val lastDownloadStartMsByKey = ConcurrentHashMap<String, Long>()
  private val lastPageUrlByTab = ConcurrentHashMap<String, String>()
  private val lastUserAgentByTab = ConcurrentHashMap<String, String>()
  private val latestYtVisitorData = ConcurrentHashMap<String, String>()
  private val lastDispatchedSessionRef = AtomicReference<SessionDispatchKey?>(null)
  private val lastDispatchedSessionByVid = ConcurrentHashMap<String, SessionDispatchKey>()
  private val loggedVideoPlaybackDiagByVid = ConcurrentHashMap<String, Int>()
  private val lastJsPoTokenByVid = ConcurrentHashMap<String, String>()
  private val lastIngestedLiveStreamByKey = ConcurrentHashMap<String, String>()
  private val serviceWorkerInstalled = AtomicBoolean(false)
  private val docStartHookLock = Any()
  private val docStartHookWebViews: MutableSet<WebView> =
    Collections.newSetFromMap(WeakHashMap<WebView, Boolean>())
  private val mediaTeardownTabs = ConcurrentHashMap.newKeySet<String>()
  private val lastCookieFlushMs = AtomicLong(0L)
  private val lastInterceptedPot = AtomicReference("")
  private val lastLoggedPoTokenByVid = ConcurrentHashMap<String, String>()
  private val pendingGlobalPoToken = AtomicReference("")
  private val cachedActiveYoutubeVideoId = AtomicReference("")
  private val pendingPauseTimersRef = AtomicReference<Runnable?>(null)
  private val pendingBackgroundPauseRef = AtomicReference<Runnable?>(null)

  @Volatile private var currentSettings: AppSettingsDto = AppSettingsDto()
  @Volatile private var hostCallbacks: BrowserHostCallbacks? = null
  @Volatile private var isPausedState: Boolean = true
  @Volatile private var activeTabUrl: String = ""
  @Volatile private var activeTabYoutubeVideoId: String = ""
  @Volatile private var activeTabUserAgent: String = ""

  fun attachCallbacks(callbacks: BrowserHostCallbacks?) {
    hostCallbacks = callbacks
  }

  /**
   * Initializes the browser engine lazily on the first tap of the Browser icon.
   */
  fun ensureInitialized(context: Context, settings: AppSettingsDto) {
    currentSettings = settings
    applyOrbotProxy(
      enabled = settings.orbotEnabled,
      host = settings.orbotSocksHost,
      socksPort = settings.orbotSocksPort,
      httpPort = settings.orbotHttpPort,
    )
    if (!_state.value.initialized) {
      installServiceWorkerInterceptorIfSupported()
      createNewTab(context = context, initialUrl = null, select = true)
      _state.value = _state.value.copy(initialized = true)
    }
    resumeActive()
  }

  private fun installServiceWorkerInterceptorIfSupported() {
    if (!serviceWorkerInstalled.compareAndSet(false, true)) return
    val compatSupported =
      runCatching {
        WebViewFeature.isFeatureSupported(WebViewFeature.SERVICE_WORKER_BASIC_USAGE) &&
          WebViewFeature.isFeatureSupported(
            WebViewFeature.SERVICE_WORKER_SHOULD_INTERCEPT_REQUEST
          )
      }.getOrDefault(false)
    if (compatSupported) {
      val installedCompat =
        runCatching {
          ServiceWorkerControllerCompat.getInstance().setServiceWorkerClient(
            object : ServiceWorkerClientCompat() {
              override fun shouldInterceptRequest(
                request: WebResourceRequest,
              ): WebResourceResponse? {
                inspectServiceWorkerRequest(request)
                // Always return null from ServiceWorker client so YouTube playback is never interfered with.
                return null
              }
            }
          )
          true
        }.onFailure { err ->
          Log.w(TAG, "ServiceWorkerControllerCompat hook failed, trying platform API: ${err.message}")
        }.getOrDefault(false)
      if (installedCompat) return
    }

    val installedPlatform =
      runCatching {
        android.webkit.ServiceWorkerController.getInstance().setServiceWorkerClient(
          object : android.webkit.ServiceWorkerClient() {
            override fun shouldInterceptRequest(
              request: WebResourceRequest,
            ): WebResourceResponse? {
              inspectServiceWorkerRequest(request)
              // Always return null from ServiceWorker client so YouTube playback is never interfered with.
              return null
            }
          }
        )
        true
      }.onFailure { err ->
        Log.w(TAG, "Platform ServiceWorkerController hook unavailable: ${err.message}")
      }.getOrDefault(false)

    if (!installedPlatform) {
      serviceWorkerInstalled.set(false)
    }
  }

  /**
   * Pure ServiceWorker-thread inspector (ZERO WebView/CookieManager calls, always returns null
   * in caller). Captures `pot=` (plus `id=`/`ei=` diagnostics) on `googlevideo.com/videoplayback`
   * and `X-Goog-Visitor-Id` on `/youtubei/v1/player`.
   */
  private fun inspectServiceWorkerRequest(request: WebResourceRequest) {
    val reqUri = request.url ?: return
    val reqUrl = reqUri.toString()
    if (request.method.equals("OPTIONS", ignoreCase = true)) return

    val reqHost = reqUri.host?.lowercase(Locale.US).orEmpty()
    val reqPath = reqUri.path?.lowercase(Locale.US).orEmpty()
    val isGvsPlayback =
      (reqHost.endsWith(".googlevideo.com") || reqHost == "googlevideo.com") &&
        reqPath.contains("/videoplayback")
    val isYtPlayer =
      (reqHost == "youtube.com" || reqHost.endsWith(".youtube.com")) &&
        reqPath.contains("/youtubei/v1/player")
    if (!isGvsPlayback && !isYtPlayer) return

    val sourceUrl =
      findRequestHeaderIgnoreCase(request.requestHeaders, "Referer")
        .orEmpty()
        .ifBlank {
          findRequestHeaderIgnoreCase(request.requestHeaders, "Origin").orEmpty()
        }
        .ifBlank { _currentYouTubeUrl.value.orEmpty() }

    if (isGvsPlayback) {
      sniffYoutubeVideoPlaybackFromIntercept(
        tabId = _state.value.activeTabId.orEmpty(),
        pageUrl = sourceUrl,
        reqUrl = reqUrl,
        request = request,
        source = "sw_gvs",
      )
    } else {
      sniffYoutubePlayerHeadersFromIntercept(
        pageUrl = sourceUrl,
        reqUrl = reqUrl,
        request = request,
        source = "sw_player",
      )
    }
  }

  fun syncSettings(settings: AppSettingsDto) {
    val prev = currentSettings
    currentSettings = settings
    if (!_state.value.initialized) return

    applyOrbotProxy(
      enabled = settings.orbotEnabled,
      host = settings.orbotSocksHost,
      socksPort = settings.orbotSocksPort,
      httpPort = settings.orbotHttpPort,
    )

    val uaChanged =
      prev.activeHttpUa != settings.activeHttpUa ||
        prev.activeHttpsUa != settings.activeHttpsUa ||
        prev.customUserAgents != settings.customUserAgents
    if (uaChanged) {
      val activeId = _state.value.activeTabId
      webViews.forEach { (tabId, webView) ->
        val tabUrl = lastPageUrlByTab[tabId].orEmpty()
        val resolvedUa = resolveCleanChromeUserAgent(tabUrl, settings)
        lastUserAgentByTab[tabId] = resolvedUa
        if (tabId == activeId) {
          activeTabUserAgent = resolvedUa
        }
        webView.settings.userAgentString = resolvedUa
      }
    }
  }

  fun getActiveWebView(): OneForAllWebView? {
    val activeId = _state.value.activeTab?.id ?: return null
    return webViews[activeId]
  }

  fun getSniffedEntries(tabId: String): List<SniffedMediaInputDto> =
    synchronized(sniffedLock) {
      sniffedEntriesByTab[tabId]?.values?.toList().orEmpty()
    }

  fun getSniffedAssetsForActiveTab(): List<SniffedBrowserAsset> {
    val activeId = _state.value.activeTab?.id ?: return emptyList()
    return sniffedAssetsByTab[activeId]?.toList()?.asReversed().orEmpty()
  }

  fun getCookiesForUrl(url: String): String {
    if (url.isBlank()) return ""
    return runCatching { CookieManager.getInstance().getCookie(url).orEmpty() }.getOrDefault("")
  }

  fun getActiveTabContext(): Pair<String, String> = Pair(activeTabUrl, activeTabUserAgent)

  private fun getKnownSniffedTotalBytes(tabId: String, canonicalUrl: String): Long =
    synchronized(sniffedLock) {
      sniffedTotalBytesByTab[tabId]?.get(canonicalUrl) ?: 0L
    }

  private fun clearTabSniffedMedia(tabId: String) {
    synchronized(sniffedLock) {
      sniffedEntriesByTab[tabId]?.clear()
      sniffedTotalBytesByTab[tabId]?.clear()
    }
    sniffedAssetsByTab[tabId]?.clear()
  }

  private fun getSniffedCount(tabId: String): Int =
    synchronized(sniffedLock) {
      sniffedEntriesByTab[tabId]?.size ?: 0
    }

  fun resolveUserAgentForUrl(url: String): String =
    resolveCleanChromeUserAgent(url, currentSettings)

  fun createNewTab(
    context: Context,
    initialUrl: String? = null,
    select: Boolean = true,
  ): String {
    val tabId = "tab_${UUID.randomUUID().toString().take(8)}"
    val appContext = context.applicationContext
    val webView = createConfiguredWebView(appContext, tabId)
    webViews[tabId] = webView
    synchronized(sniffedLock) {
      sniffedEntriesByTab[tabId] = LinkedHashMap()
      sniffedTotalBytesByTab[tabId] = LinkedHashMap()
    }
    val cleanInitialUrl = initialUrl?.trim()?.takeIf { it.isNotEmpty() }
    val isHome = cleanInitialUrl == null
    lastPageUrlByTab[tabId] = cleanInitialUrl.orEmpty()

    val ytVid = cleanInitialUrl?.let(::extractYouTubeVideoId)
    val newTab =
      BrowserTabState(
        id = tabId,
        title = cleanInitialUrl ?: "New Tab",
        url = cleanInitialUrl.orEmpty(),
        isHomePage = isHome,
        youtubeVideoId = ytVid,
      )

    val updatedTabs = _state.value.tabs + newTab
    _state.value =
      _state.value.copy(
        initialized = true,
        tabs = updatedTabs,
        activeTabId =
          if (select || _state.value.activeTabId == null) tabId else _state.value.activeTabId,
      )
    syncActiveYouTubeFlows()

    if (cleanInitialUrl != null) {
      loadUrlInTab(tabId, cleanInitialUrl)
    }
    if (select) {
      resumeActive()
    }
    return tabId
  }

  fun selectTab(tabId: String) {
    if (_state.value.tabs.none { it.id == tabId }) return
    val prevId = _state.value.activeTabId
    if (prevId != null && prevId != tabId) {
      webViews[prevId]?.let { prev ->
        runCatching { prev.evaluateJavascript(PAUSE_MEDIA_JS, null) }
      }
    }
    _state.value = _state.value.copy(activeTabId = tabId)
    syncActiveYouTubeFlows()
    if (!isPausedState) {
      val nextIsHome = _state.value.activeTab?.isHomePage == true
      webViews[tabId]?.let { wv ->
        runCatching {
          if (nextIsHome) {
            wv.evaluateJavascript(PAUSE_MEDIA_JS, null)
          } else {
            wv.visibility = View.VISIBLE
            wv.onResume()
            wv.resumeTimers()
          }
        }
      }
    }
  }

  fun closeTab(context: Context, tabId: String) {
    val currentTabs = _state.value.tabs
    val idx = currentTabs.indexOfFirst { it.id == tabId }
    if (idx < 0) return

    webViews.remove(tabId)?.let { destroyWebViewSafely(it) }
    synchronized(sniffedLock) {
      sniffedEntriesByTab.remove(tabId)
      sniffedTotalBytesByTab.remove(tabId)
    }
    sniffedAssetsByTab.remove(tabId)
    lastPageUrlByTab.remove(tabId)
    lastUserAgentByTab.remove(tabId)
    mediaTeardownTabs.remove(tabId)

    val remaining = currentTabs.filterNot { it.id == tabId }
    if (remaining.isEmpty()) {
      _state.value = _state.value.copy(tabs = emptyList(), activeTabId = null)
      syncActiveYouTubeFlows()
      createNewTab(context = context, initialUrl = null, select = true)
    } else {
      val nextActive =
        if (_state.value.activeTabId == tabId) {
          remaining[(idx - 1).coerceAtLeast(0)].id
        } else {
          _state.value.activeTabId
        }
      _state.value = _state.value.copy(tabs = remaining, activeTabId = nextActive)
      syncActiveYouTubeFlows()
      if (!isPausedState && nextActive != null) {
        webViews[nextActive]?.onResume()
      }
    }
  }

  fun loadUrlOrSearch(rawInput: String) {
    val activeId = _state.value.activeTab?.id ?: return
    val normalized = normalizeUrlOrSearch(rawInput)
    if (normalized.isEmpty()) return
    loadUrlInTab(activeId, normalized)
  }

  fun loadUrlInTab(tabId: String, url: String) {
    if (isOnionHost(url) && !currentSettings.orbotEnabled) {
      hostCallbacks?.onOnionBlockedNeedsOrbot()
      return
    }
    val wv = webViews[tabId] ?: return
    val changedLogical = !isSameLogicalPage(lastPageUrlByTab[tabId].orEmpty(), url)
    if (changedLogical) {
      clearTabSniffedMedia(tabId)
      wv.resetScrollTopState()
    }
    lastPageUrlByTab[tabId] = url
    val resolvedUa = resolveCleanChromeUserAgent(url, currentSettings)
    lastUserAgentByTab[tabId] = resolvedUa
    wv.settings.userAgentString = resolvedUa
    val retainedCount = sniffedEntriesByTab[tabId]?.size ?: 0
    val ytVid = extractYouTubeVideoId(url)
    if (tabId == _state.value.activeTabId) {
      activeTabUrl = url
      activeTabUserAgent = resolvedUa
      val vidStr = ytVid.orEmpty()
      activeTabYoutubeVideoId = vidStr
      cachedActiveYoutubeVideoId.set(vidStr)
    }
    updateTab(tabId) {
      it.copy(
        url = url,
        isHomePage = false,
        isLoading = true,
        progress = 10,
        blockedCount = 0,
        sniffedMediaCount = retainedCount,
        sniffedRevision = if (retainedCount == 0) 0 else it.sniffedRevision,
        youtubeVideoId = ytVid,
        detectedDownloadUrl = if (changedLogical) null else it.detectedDownloadUrl,
        detectedDownloadFileName = if (changedLogical) null else it.detectedDownloadFileName,
        detectedDownloadMimeType = if (changedLogical) null else it.detectedDownloadMimeType,
        detectedDownloadContentLength = if (changedLogical) 0L else it.detectedDownloadContentLength,
        detectedDownloadHeaders = if (changedLogical) emptyMap() else it.detectedDownloadHeaders,
      )
    }
    wv.loadUrl(url)
  }

  fun goHome() {
    val activeId = _state.value.activeTab?.id ?: return
    val wv = webViews[activeId]
    wv?.stopLoading()
    wv?.resetScrollTopState()
    clearTabSniffedMedia(activeId)
    lastPageUrlByTab[activeId] = ""
    activeTabUrl = ""
    activeTabYoutubeVideoId = ""
    cachedActiveYoutubeVideoId.set("")
    updateTab(activeId) {
      it.copy(
        title = "New Tab",
        url = "",
        isHomePage = true,
        isLoading = false,
        progress = 0,
        isAtTop = true,
        sniffedMediaCount = 0,
        sniffedRevision = 0,
        youtubeVideoId = null,
        detectedDownloadUrl = null,
        detectedDownloadFileName = null,
        detectedDownloadMimeType = null,
        detectedDownloadContentLength = 0L,
        detectedDownloadHeaders = emptyMap(),
      )
    }
  }

  fun reloadActive() {
    val active = _state.value.activeTab ?: return
    if (active.isHomePage) return
    val wv = webViews[active.id] ?: return
    if (isOnionHost(active.url) && !currentSettings.orbotEnabled) {
      hostCallbacks?.onOnionBlockedNeedsOrbot()
      return
    }
    val resolvedUa = resolveCleanChromeUserAgent(active.url, currentSettings)
    lastUserAgentByTab[active.id] = resolvedUa
    activeTabUserAgent = resolvedUa
    wv.settings.userAgentString = resolvedUa
    updateTab(active.id) { it.copy(isLoading = true, progress = 10) }
    wv.reload()
  }

  /**
   * Smoothly pauses and detaches active HTML5 `<video>`/`<audio>` decoders before reloading on an
   * AdBlock toggle so Chromium Viz avoids mid-decode `SharedImageManager::ProduceSkia` bursts.
   */
  fun reloadActiveForAdblockToggle() {
    val active = _state.value.activeTab ?: return
    if (active.isHomePage) return
    val wv = webViews[active.id] ?: return
    if (isOnionHost(active.url) && !currentSettings.orbotEnabled) {
      hostCallbacks?.onOnionBlockedNeedsOrbot()
      return
    }
    val resolvedUa = resolveCleanChromeUserAgent(active.url, currentSettings)
    lastUserAgentByTab[active.id] = resolvedUa
    activeTabUserAgent = resolvedUa
    wv.settings.userAgentString = resolvedUa
    updateTab(active.id) { it.copy(isLoading = true, progress = 10) }
    mediaTeardownTabs.add(active.id)
    runCatching {
      wv.evaluateJavascript(TEARDOWN_MEDIA_BEFORE_RELOAD_JS, null)
    }
    wv.postDelayed({
      mediaTeardownTabs.remove(active.id)
      if (webViews[active.id] === wv) {
        runCatching { wv.reload() }
      }
    }, ADBLOCK_TOGGLE_RELOAD_DELAY_MS)
  }

  fun stopLoadingActive() {
    val active = _state.value.activeTab ?: return
    webViews[active.id]?.stopLoading()
    updateTab(active.id) { it.copy(isLoading = false) }
  }

  fun goBackActive(): Boolean {
    val active = _state.value.activeTab ?: return false
    if (active.isHomePage) return false
    val wv = webViews[active.id] ?: return false
    return if (wv.canGoBack()) {
      wv.goBack()
      true
    } else {
      goHome()
      true
    }
  }

  fun goForwardActive() {
    val active = _state.value.activeTab ?: return
    val wv = webViews[active.id] ?: return
    if (wv.canGoForward()) {
      wv.goForward()
    }
  }

  /**
   * Lightweight, non-blocking background pause called from Activity `onStop` and
   * `BrowserScreen` `ON_STOP`. Defers JS media pause + `onPause()` past the synchronous
   * `visibilityChanged` frame and never flips `View.INVISIBLE` (Compose handles visibility via
   * `alpha(0f)` + `zIndex` + touch gate) so Chromium Viz never stalls app backgrounding.
   */
  fun pauseForBackground() {
    if (!_state.value.initialized) return
    cancelPendingTimerPause()
    isPausedState = true
    val activeIds =
      _state.value.tabs.filter { !it.isHomePage && it.url.isNotBlank() }.mapTo(HashSet()) { it.id }
    val runnable =
      object : Runnable {
        override fun run() {
          if (!pendingBackgroundPauseRef.compareAndSet(this, null)) return
          if (!isPausedState) return
          webViews.forEach { (id, wv) ->
            runCatching {
              if (id in activeIds) {
                wv.evaluateJavascript(PAUSE_MEDIA_JS, null)
              }
              wv.onPause()
            }
          }
        }
      }
    if (pendingBackgroundPauseRef.compareAndSet(null, runnable)) {
      mainHandler.postDelayed(runnable, DEFERRED_PAUSE_TIMERS_MS)
    }
  }

  /**
   * Pauses HTML5 playback across WebViews when switching from Browser to Downloads/Settings.
   * Avoids mid-frame `View.INVISIBLE` / destructive `webView.onPause()` so Chromium Viz keeps
   * its GPU mailboxes intact (Compose handles visibility via `alpha(0f)` + `zIndex` + touch gate).
   */
  fun pauseAll() {
    if (!_state.value.initialized) return
    if (pendingBackgroundPauseRef.get() != null) return
    if (!isPausedState) {
      isPausedState = true
      val runnable =
        object : Runnable {
          override fun run() {
            if (!pendingPauseTimersRef.compareAndSet(this, null)) return
            if (!isPausedState) return
            val activeIds =
              _state.value.tabs.filter { !it.isHomePage && it.url.isNotBlank() }
                .mapTo(HashSet()) { it.id }
            webViews.forEach { (id, wv) ->
              if (id in activeIds) {
                runCatching { wv.evaluateJavascript(PAUSE_MEDIA_JS, null) }
              }
            }
          }
        }
      pendingPauseTimersRef.getAndSet(runnable)?.let { mainHandler.removeCallbacks(it) }
      mainHandler.postDelayed(runnable, DEFERRED_PAUSE_TIMERS_MS)
    }
  }

  /**
   * Flushes WebView cookies strictly off the main thread on [Dispatchers.IO], debounced so
   * overlapping `ON_STOP` and `Activity.onStop()` callbacks never issue duplicate disk syncs.
   */
  fun flushCookiesAsync() {
    if (!_state.value.initialized) return
    val now = SystemClock.uptimeMillis()
    val prev = lastCookieFlushMs.get()
    if (now - prev < COOKIE_FLUSH_DEBOUNCE_MS) return
    if (!lastCookieFlushMs.compareAndSet(prev, now)) return
    ioScope.launch {
      runCatching { CookieManager.getInstance().flush() }
        .onFailure { Log.w(TAG, "Async CookieManager.flush skipped: ${it.message}") }
    }
  }

  fun pauseActiveForHome() {
    val activeId = _state.value.activeTab?.id ?: return
    webViews[activeId]?.let { wv ->
      runCatching { wv.evaluateJavascript(PAUSE_MEDIA_JS, null) }
    }
  }

  fun resumeActive() {
    if (!_state.value.initialized) return
    cancelPendingTimerPause()
    isPausedState = false
    val activeTab = _state.value.activeTab ?: return
    if (activeTab.isHomePage) {
      pauseActiveForHome()
      return
    }
    webViews[activeTab.id]?.let { wv ->
      runCatching {
        wv.visibility = View.VISIBLE
        wv.onResume()
        wv.resumeTimers()
      }
    }
  }

  fun destroyAll() {
    try {
      cancelPendingTimerPause()
      mainHandler.removeCallbacksAndMessages(null)
      isPausedState = true
      webViews.values.forEach { destroyWebViewSafely(it) }
      webViews.clear()
      sniffedEntriesByTab.clear()
      sniffedTotalBytesByTab.clear()
      sniffedAssetsByTab.clear()
      lastPageUrlByTab.clear()
      lastUserAgentByTab.clear()
      latestYtVisitorData.clear()
      lastDispatchedSessionRef.set(null)
      lastDispatchedSessionByVid.clear()
      loggedVideoPlaybackDiagByVid.clear()
      lastJsPoTokenByVid.clear()
      lastLoggedPoTokenByVid.clear()
      pendingGlobalPoToken.set("")
      lastIngestedLiveStreamByKey.clear()
      mediaTeardownTabs.clear()
      synchronized(docStartHookLock) { docStartHookWebViews.clear() }
      activeTabUrl = ""
      activeTabYoutubeVideoId = ""
      cachedActiveYoutubeVideoId.set("")
      cachedVisitorData.set("")
      cachedYoutubeCookies.set("")
      lastInterceptedPot.set("")
      activeTabUserAgent = ""
      _state.value = BrowserTabsUiState()
      _currentYouTubeUrl.value = null
      _currentYouTubeVideoId.value = null
    } finally {
      ioScope.cancel()
      synchronized(proxyLock) {
        proxyExecutor?.shutdown()
        proxyExecutor = null
        lastAppliedOrbotEnabled = null
        lastAppliedHost = ""
        lastAppliedPort = 0
        lastAppliedHttpPort = 0
      }
    }
  }

  private fun cancelPendingTimerPause() {
    pendingPauseTimersRef.getAndSet(null)?.let { mainHandler.removeCallbacks(it) }
    pendingBackgroundPauseRef.getAndSet(null)?.let { mainHandler.removeCallbacks(it) }
  }

  /**
   * Applies or clears the WebView [ProxyController] override using synchronized state tracking
   * so back-to-back calls never emit redundant IPCs.
   */
  fun applyOrbotProxy(
    enabled: Boolean,
    host: String,
    socksPort: Int,
    httpPort: Int,
  ) {
    val cleanHost = host.trim().ifEmpty { "127.0.0.1" }
    val cleanSocksPort = socksPort.coerceIn(1, 65535)
    val cleanHttpPort = httpPort.coerceIn(1, 65535)

    val executor: ExecutorService =
      synchronized(proxyLock) {
        if (lastAppliedOrbotEnabled == null && !enabled) {
          lastAppliedOrbotEnabled = false
          return
        }
        val unchanged =
          lastAppliedOrbotEnabled == enabled &&
            (!enabled ||
              (lastAppliedHost == cleanHost &&
                lastAppliedPort == cleanSocksPort &&
                lastAppliedHttpPort == cleanHttpPort))
        if (unchanged) return

        if (!WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
          Log.w(TAG, "PROXY_OVERRIDE unsupported by system WebView")
          return
        }

        lastAppliedOrbotEnabled = enabled
        lastAppliedHost = if (enabled) cleanHost else ""
        lastAppliedPort = if (enabled) cleanSocksPort else 0
        lastAppliedHttpPort = if (enabled) cleanHttpPort else 0

        proxyExecutor ?: Executors.newSingleThreadExecutor().also { proxyExecutor = it }
      }

    val controller = ProxyController.getInstance()
    if (enabled) {
      val config =
        ProxyConfig.Builder()
          .addProxyRule("socks5://$cleanHost:$cleanSocksPort")
          .addProxyRule("http://$cleanHost:$cleanHttpPort")
          .build()
      runCatching {
        controller.setProxyOverride(config, executor) {
          Log.i(
            TAG,
            "Applied Orbot proxy override (socks5://$cleanHost:$cleanSocksPort, http://$cleanHost:$cleanHttpPort)",
          )
        }
      }.onFailure { err ->
        synchronized(proxyLock) { lastAppliedOrbotEnabled = null }
        Log.w(TAG, "setProxyOverride failed: ${err.message}")
      }
    } else {
      runCatching {
        controller.clearProxyOverride(executor) {
          Log.i(TAG, "Cleared Orbot proxy override")
        }
      }.onFailure { err ->
        synchronized(proxyLock) { lastAppliedOrbotEnabled = null }
        Log.w(TAG, "clearProxyOverride failed: ${err.message}")
      }
    }
  }

  @SuppressLint("SetJavaScriptEnabled")
  private fun createConfiguredWebView(context: Context, tabId: String): OneForAllWebView {
    val webView =
      (context.applicationContext as? OneForAllApp)?.consumePrewarmedWebView()
        ?: OneForAllWebView(context)
    val s = webView.settings
    s.javaScriptEnabled = true
    s.domStorageEnabled = true
    @Suppress("DEPRECATION")
    s.databaseEnabled = true
    // Block unprompted JS popups/popunders so ad scripts cannot spawn orphaned WebViews/Surfaces
    s.javaScriptCanOpenWindowsAutomatically = false
    s.setSupportMultipleWindows(true)
    s.allowFileAccess = true
    s.allowContentAccess = true
    s.mediaPlaybackRequiresUserGesture = false
    s.useWideViewPort = true
    s.loadWithOverviewMode = true
    s.builtInZoomControls = true
    s.displayZoomControls = false
    s.mixedContentMode = WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE
    val initialUa = resolveCleanChromeUserAgent("https://", currentSettings)
    lastUserAgentByTab[tabId] = initialUa
    s.userAgentString = initialUa

    if (WebViewFeature.isFeatureSupported(WebViewFeature.ALGORITHMIC_DARKENING)) {
      WebSettingsCompat.setAlgorithmicDarkeningAllowed(s, true)
    }

    val cookieManager = CookieManager.getInstance()
    cookieManager.setAcceptCookie(true)
    cookieManager.setAcceptThirdPartyCookies(webView, true)

    webView.addJavascriptInterface(BrowserJsBridge(tabId), JS_BRIDGE_NAME)
    webView.addJavascriptInterface(OneForAllYtHook(tabId), YT_HOOK_BRIDGE_NAME)

    if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
      runCatching {
        WebViewCompat.addDocumentStartJavaScript(
          webView,
          YT_DOCUMENT_START_HOOK_JS,
          YT_DOCUMENT_START_ORIGINS,
        )
        synchronized(docStartHookLock) { docStartHookWebViews.add(webView) }
      }.onFailure { err ->
        Log.w(TAG, "addDocumentStartJavaScript unavailable, using onPageStarted fallback: ${err.message}")
      }
    }

    webView.setOnScrollChangeListener { _, _, scrollY, _, _ ->
      val atTop = scrollY <= 0 && !webView.canScrollVertically(-1) && webView.pageScrollTopZero
      if (!atTop) {
        webView.cancelPullRefreshGesture()
      }
      val cur = _state.value.tabs.firstOrNull { it.id == tabId }
      if (cur != null && cur.isAtTop != atTop) {
        updateTab(tabId) { it.copy(isAtTop = atTop) }
      }
    }

    webView.setOnLongClickListener { view ->
      val hit = (view as? WebView)?.hitTestResult
      val extra = hit?.extra?.trim().orEmpty()
      val hitType = hit?.type ?: WebView.HitTestResult.UNKNOWN_TYPE
      val isMediaHit =
        hitType == WebView.HitTestResult.IMAGE_TYPE ||
          hitType == WebView.HitTestResult.SRC_IMAGE_ANCHOR_TYPE ||
          (hitType == WebView.HitTestResult.SRC_ANCHOR_TYPE &&
            (isSniffableGenericMediaUrl(extra) || isLikelyDirectFileLink(extra)))
      if (isMediaHit && (extra.startsWith("http://", true) || extra.startsWith("https://", true))) {
        val referer = lastPageUrlByTab[tabId]?.takeIf { it.isNotBlank() }
        val ua = (view as? WebView)?.settings?.userAgentString
        val canonUrl = canonicalizeMediaUrl(extra)
        ioScope.launch {
          val cookie = runCatching { CookieManager.getInstance().getCookie(extra) }.getOrNull()
          val origin = extractOrigin(referer)
          val rawHeaders = buildMap {
            if (!cookie.isNullOrBlank()) put("Cookie", cookie)
            if (!ua.isNullOrBlank()) put("User-Agent", ua)
            if (referer != null) put("Referer", referer)
            if (origin != null) put("Origin", origin)
          }
          val headers = sanitizeMediaRequestHeaders(rawHeaders)
          val knownTotal = getKnownSniffedTotalBytes(tabId, canonUrl)
          mainHandler.post {
            updateTab(tabId) {
              it.copy(
                detectedDownloadUrl = extra,
                detectedDownloadFileName = null,
                detectedDownloadMimeType = null,
                detectedDownloadContentLength = knownTotal,
                detectedDownloadHeaders = headers,
              )
            }
          }
        }
      }
      false
    }

    webView.setDownloadListener { url, userAgent, contentDisposition, mimetype, contentLength ->
      val lower = url.lowercase(Locale.US)
      if (lower.startsWith("blob:") || lower.startsWith("data:")) {
        val suggested = sanitizeFileName(URLUtil.guessFileName(url, contentDisposition, mimetype))
        triggerJsBlobCapture(webView, url, suggested, mimetype.orEmpty())
      } else {
        val canonUrl = canonicalizeMediaUrl(url)
        if (!shouldAcceptDownloadStart(canonUrl)) {
          Log.d(TAG, "Debounced duplicate onDownloadStart for $canonUrl")
          return@setDownloadListener
        }
        val knownTotal = getKnownSniffedTotalBytes(tabId, canonUrl)
        val safeLength = maxOf(contentLength.coerceAtLeast(0L), knownTotal)
        val suggested =
          parseContentDispositionFilename(contentDisposition)
            ?: URLUtil.guessFileName(url, contentDisposition, mimetype)
        val cleanMime = mimetype?.trim()?.takeIf { it.isNotEmpty() }
        val referer =
          lastPageUrlByTab[tabId]?.takeIf { it.isNotBlank() }
            ?: activeTabUrl.takeIf { it.isNotBlank() }
        val resolvedUa =
          userAgent?.takeIf { it.isNotBlank() }
            ?: lastUserAgentByTab[tabId]?.takeIf { it.isNotBlank() }
            ?: activeTabUserAgent.takeIf { it.isNotBlank() }
        ioScope.launch {
          val cookie = getCookiesForUrl(url)
          val origin = extractOrigin(referer)
          val rawHeaders = buildMap {
            if (cookie.isNotBlank()) put("Cookie", cookie)
            if (!resolvedUa.isNullOrBlank()) put("User-Agent", resolvedUa)
            if (referer != null) put("Referer", referer)
            if (origin != null) put("Origin", origin)
          }
          val headers = sanitizeMediaRequestHeaders(rawHeaders)
          mainHandler.post {
            updateTab(tabId) {
              it.copy(
                detectedDownloadUrl = url,
                detectedDownloadFileName = suggested,
                detectedDownloadMimeType = cleanMime,
                detectedDownloadContentLength = safeLength,
                detectedDownloadHeaders = headers,
              )
            }
            hostCallbacks?.onWebViewDownloadTriggered(
              url = url,
              fileName = suggested,
              headers = headers,
              mimeType = cleanMime,
              contentLength = safeLength,
            )
          }
        }
      }
    }

    webView.webViewClient =
      object : WebViewClient() {
        override fun shouldOverrideUrlLoading(
          view: WebView,
          request: WebResourceRequest,
        ): Boolean {
          val targetUrl = request.url?.toString().orEmpty()
          if (targetUrl.isEmpty()) return false
          val lower = targetUrl.lowercase(Locale.US)

          // Hand off torrent/magnet/ed2k links directly into Rust download engine
          if (
            lower.startsWith("magnet:?") ||
              lower.startsWith("ed2k://") ||
              lower.endsWith(".torrent")
          ) {
            hostCallbacks?.onDownloadRequested(targetUrl, null, emptyMap())
            return true
          }

          if (lower.startsWith("blob:") || lower.startsWith("data:")) {
            triggerJsBlobCapture(view, targetUrl, "download.bin", "application/octet-stream")
            return true
          }

          if (!lower.startsWith("http://") && !lower.startsWith("https://")) {
            return true
          }

          // Block .onion clearnet DNS leak if Orbot is disabled
          if (isOnionHost(targetUrl) && !currentSettings.orbotEnabled) {
            hostCallbacks?.onOnionBlockedNeedsOrbot()
            return true
          }

          val resolvedUa = resolveCleanChromeUserAgent(targetUrl, currentSettings)
          lastUserAgentByTab[tabId] = resolvedUa
          view.settings.userAgentString = resolvedUa
          lastPageUrlByTab[tabId] = targetUrl
          val ytVid = extractYouTubeVideoId(targetUrl)
          if (tabId == _state.value.activeTabId) {
            activeTabUrl = targetUrl
            activeTabUserAgent = resolvedUa
            val vidStr = ytVid.orEmpty()
            activeTabYoutubeVideoId = vidStr
            cachedActiveYoutubeVideoId.set(vidStr)
          }
          updateTab(tabId) {
            it.copy(
              url = targetUrl,
              isHomePage = false,
              canGoBack = view.canGoBack(),
              canGoForward = view.canGoForward(),
              youtubeVideoId = ytVid,
            )
          }
          return false
        }

        override fun onPageStarted(view: WebView, url: String?, favicon: Bitmap?) {
          val safeUrl = url.orEmpty()
          val prevUrl = lastPageUrlByTab[tabId].orEmpty()
          val changedLogicalPage = safeUrl.isNotEmpty() && !isSameLogicalPage(prevUrl, safeUrl)
          if (changedLogicalPage) {
            clearTabSniffedMedia(tabId)
            (view as? OneForAllWebView)?.resetScrollTopState()
          }
          lastPageUrlByTab[tabId] = safeUrl
          val retainedCount = getSniffedCount(tabId)
          val ytVid = extractYouTubeVideoId(safeUrl)
          if (tabId == _state.value.activeTabId) {
            activeTabUrl = safeUrl
            val vidStr = ytVid.orEmpty()
            activeTabYoutubeVideoId = vidStr
            cachedActiveYoutubeVideoId.set(vidStr)
          }
          updateTab(tabId) {
            it.copy(
              url = safeUrl,
              isHomePage = safeUrl.isBlank() || safeUrl == "about:blank",
              isLoading = true,
              progress = 15,
              canGoBack = view.canGoBack(),
              canGoForward = view.canGoForward(),
              sniffedMediaCount = retainedCount,
              sniffedRevision = if (changedLogicalPage || retainedCount == 0) 0 else it.sniffedRevision,
              youtubeVideoId = ytVid,
              detectedDownloadUrl = if (changedLogicalPage) null else it.detectedDownloadUrl,
              detectedDownloadFileName = if (changedLogicalPage) null else it.detectedDownloadFileName,
              detectedDownloadMimeType = if (changedLogicalPage) null else it.detectedDownloadMimeType,
              detectedDownloadContentLength = if (changedLogicalPage) 0L else it.detectedDownloadContentLength,
              detectedDownloadHeaders = if (changedLogicalPage) emptyMap() else it.detectedDownloadHeaders,
            )
          }
          if (isYouTubeUrl(safeUrl)) {
            injectYouTubePlayerHook(view, tabId, safeUrl)
          }
        }

        override fun doUpdateVisitedHistory(view: WebView, url: String?, isReload: Boolean) {
          val safeUrl = url.orEmpty()
          if (safeUrl.startsWith("http://") || safeUrl.startsWith("https://")) {
            val prevUrl = lastPageUrlByTab[tabId].orEmpty()
            val changedLogicalPage = !isSameLogicalPage(prevUrl, safeUrl)
            if (changedLogicalPage) {
              clearTabSniffedMedia(tabId)
            }
            lastPageUrlByTab[tabId] = safeUrl
            val retainedCount = getSniffedCount(tabId)
            val ytVid = extractYouTubeVideoId(safeUrl)
            if (tabId == _state.value.activeTabId) {
              activeTabUrl = safeUrl
              val vidStr = ytVid.orEmpty()
              activeTabYoutubeVideoId = vidStr
              cachedActiveYoutubeVideoId.set(vidStr)
            }
            updateTab(tabId) {
              it.copy(
                url = safeUrl,
                isHomePage = false,
                canGoBack = view.canGoBack(),
                canGoForward = view.canGoForward(),
                sniffedMediaCount = retainedCount,
                sniffedRevision = if (changedLogicalPage) 0 else it.sniffedRevision,
                youtubeVideoId = ytVid,
                detectedDownloadUrl = if (changedLogicalPage) null else it.detectedDownloadUrl,
                detectedDownloadFileName = if (changedLogicalPage) null else it.detectedDownloadFileName,
                detectedDownloadMimeType = if (changedLogicalPage) null else it.detectedDownloadMimeType,
                detectedDownloadContentLength = if (changedLogicalPage) 0L else it.detectedDownloadContentLength,
                detectedDownloadHeaders = if (changedLogicalPage) emptyMap() else it.detectedDownloadHeaders,
              )
            }
            injectLightweightUrlObserver(view, tabId)
            if (isYouTubeUrl(safeUrl)) {
              injectYouTubePlayerHook(view, tabId, safeUrl)
            }
          }
        }

        override fun onPageCommitVisible(view: WebView, url: String?) {
          injectLightweightUrlObserver(view, tabId)
          if (!url.isNullOrBlank()) {
            if (isYouTubeUrl(url)) {
              injectYouTubePlayerHook(view, tabId, url)
            }
            injectAdblockCosmeticsAsync(view, tabId, url)
          }
        }

        override fun onPageFinished(view: WebView, url: String?) {
          val safeUrl = url.orEmpty()
          if (safeUrl.startsWith("http://") || safeUrl.startsWith("https://")) {
            lastPageUrlByTab[tabId] = safeUrl
          }
          injectLightweightUrlObserver(view, tabId)
          if (safeUrl.isNotBlank()) {
            injectAdblockCosmeticsAsync(view, tabId, safeUrl)
          }
          val effectiveUrl = if (safeUrl.isNotBlank()) safeUrl else lastPageUrlByTab[tabId].orEmpty()
          if (isYouTubeUrl(effectiveUrl)) {
            injectYouTubePlayerHook(view, tabId, effectiveUrl)
          }
          val ytVid = extractYouTubeVideoId(effectiveUrl)
          if (tabId == _state.value.activeTabId) {
            activeTabUrl = effectiveUrl
            val vidStr = ytVid.orEmpty()
            activeTabYoutubeVideoId = vidStr
            cachedActiveYoutubeVideoId.set(vidStr)
          }
          updateTab(tabId) {
            it.copy(
              url = effectiveUrl.ifBlank { it.url },
              title = view.title?.takeIf { t -> t.isNotBlank() } ?: it.title,
              isLoading = false,
              progress = 100,
              canGoBack = view.canGoBack(),
              canGoForward = view.canGoForward(),
              isAtTop = view.scrollY <= 0,
              youtubeVideoId = ytVid,
            )
          }
        }

        override fun shouldInterceptRequest(
          view: WebView,
          request: WebResourceRequest,
        ): WebResourceResponse? {
          val reqUrl = request.url?.toString() ?: return null
          val pageUrl = lastPageUrlByTab[tabId].orEmpty()
          val isOptionsPreflight = request.method.equals("OPTIONS", ignoreCase = true)

          // Capture live YouTube GVS streams, visitorData & PO token (`pot=`) at the VERY TOP
          // BEFORE any .onion, AdBlock, media, or early-return checks.
          // Strict Chrome_IOThread invariant: ZERO WebView/CookieManager calls in this method.
          val reqUri = request.url
          val reqHost = reqUri?.host?.lowercase(Locale.US).orEmpty()
          val reqPath = reqUri?.path?.lowercase(Locale.US).orEmpty()
          val isGvsPlayback =
            (reqHost.endsWith(".googlevideo.com") || reqHost == "googlevideo.com") &&
              reqPath.contains("/videoplayback")
          val isYtPlayer =
            (reqHost == "youtube.com" || reqHost.endsWith(".youtube.com")) &&
              reqPath.contains("/youtubei/v1/player")
          if (!isOptionsPreflight) {
            if (isGvsPlayback) {
              sniffYoutubeVideoPlaybackFromIntercept(
                tabId = tabId,
                pageUrl = pageUrl,
                reqUrl = reqUrl,
                request = request,
                source = "intercept_gvs",
              )
            } else if (isYtPlayer) {
              sniffYoutubePlayerHeadersFromIntercept(
                pageUrl = pageUrl,
                reqUrl = reqUrl,
                request = request,
                source = "intercept_player",
              )
            }
          }

          // Hard DNS-leak guard: never let .onion sub-requests resolve if Orbot is OFF
          if (isOnionHost(reqUrl) && !currentSettings.orbotEnabled) {
            return buildBlockedCorsResponse(request)
          }

          // Always return null for googlevideo.com/videoplayback so playback is never interrupted.
          if (isGvsPlayback) {
            return null
          }

          // Explicit YouTube ad telemetry guard (respects per-site whitelist)
          if (isBlockedYouTubeAdTelemetryUrl(reqUrl) && isAdblockEnabledForPage(pageUrl)) {
            if (!isOptionsPreflight) {
              mainHandler.post {
                updateTab(tabId) { it.copy(blockedCount = it.blockedCount + 1) }
              }
            }
            return buildBlockedCorsResponse(request)
          }

          // Brave AdBlock (brave/adblock-rust) zero-allocation stack-buffered fast path + per-site whitelist
          val resTypeCode = inferResourceTypeCode(request, reqUrl)
          if (NativeRustBridge.safeShouldBlockUrlFast(reqUrl, pageUrl, resTypeCode)) {
            if (!isOptionsPreflight) {
              mainHandler.post {
                updateTab(tabId) { it.copy(blockedCount = it.blockedCount + 1) }
              }
            }
            return buildBlockedCorsResponse(request)
          }

          // Passive media/file sniffing strictly AFTER AdBlock checks (zero WebView calls on Chrome_IOThread)
          if (!isOptionsPreflight) {
            val reqHeaders = request.requestHeaders ?: emptyMap()
            val isYtPage = isYouTubeUrl(pageUrl)
            if (!isYtPage && isSniffableAssetRequest(reqUrl, reqHeaders)) {
              recordSniffedBrowserAsset(
                tabId = tabId,
                reqUrl = reqUrl,
                pageUrl = pageUrl,
                reqHeaders = reqHeaders,
              )
              if (isSniffableGenericMediaUrl(reqUrl)) {
                recordSniffedGenericMedia(
                  tabId = tabId,
                  reqUrl = reqUrl,
                  reqHeaders = reqHeaders,
                )
              }
            }
          }

          return null
        }
      }

    webView.webChromeClient =
      object : WebChromeClient() {
        override fun onProgressChanged(view: WebView, newProgress: Int) {
          updateTab(tabId) {
            it.copy(
              progress = newProgress,
              isLoading = newProgress < 100,
              canGoBack = view.canGoBack(),
              canGoForward = view.canGoForward(),
            )
          }
        }

        override fun onReceivedTitle(view: WebView, title: String?) {
          if (!title.isNullOrBlank()) {
            updateTab(tabId) { it.copy(title = title) }
          }
        }

        override fun onShowFileChooser(
          webView: WebView,
          filePathCallback: ValueCallback<Array<Uri>>,
          fileChooserParams: FileChooserParams,
        ): Boolean {
          val cb = hostCallbacks ?: return false
          cb.onFileChooserRequested(filePathCallback, fileChooserParams)
          return true
        }

        override fun onPermissionRequest(request: PermissionRequest) {
          val allowed =
            request.resources.filter { res ->
              res == PermissionRequest.RESOURCE_PROTECTED_MEDIA_ID ||
                res == PermissionRequest.RESOURCE_AUDIO_CAPTURE ||
                res == PermissionRequest.RESOURCE_VIDEO_CAPTURE
            }
          if (allowed.isNotEmpty()) {
            request.grant(allowed.toTypedArray())
          } else {
            request.deny()
          }
        }

        override fun onCreateWindow(
          view: WebView,
          isDialog: Boolean,
          isUserGesture: Boolean,
          resultMsg: Message?,
        ): Boolean {
          if (!isUserGesture) return false
          val transport = resultMsg?.obj as? WebView.WebViewTransport ?: return false
          val newTabId = createNewTab(context = view.context, initialUrl = null, select = true)
          val childWebView = webViews[newTabId] ?: return false
          transport.webView = childWebView
          resultMsg.sendToTarget()
          return true
        }

        override fun onCloseWindow(window: WebView?) {
          val target = window ?: return
          val targetTabId = webViews.entries.firstOrNull { it.value === target }?.key ?: return
          closeTab(context = target.context, tabId = targetTabId)
        }
      }

    return webView
  }

  private fun hasDocumentStartHookForUrl(webView: WebView, url: String): Boolean {
    val installed = synchronized(docStartHookLock) { webView in docStartHookWebViews }
    if (!installed) return false
    val host = extractHostDomain(url)
    return host == "m.youtube.com" || host == "www.youtube.com" || host == "music.youtube.com"
  }

  private fun injectLightweightUrlObserver(webView: WebView, tabId: String) {
    if (tabId in mediaTeardownTabs) return
    runCatching {
      webView.evaluateJavascript(SPA_URL_OBSERVER_JS, null)
      webView.evaluateJavascript(SCROLL_TOP_OBSERVER_JS, null)
    }
  }

  private fun injectYouTubePlayerHook(webView: WebView, tabId: String, pageUrl: String) {
    if (tabId in mediaTeardownTabs) return
    if (hasDocumentStartHookForUrl(webView, pageUrl)) {
      // Document-start script is already active before base.js; only re-run inspection on SPA hops.
      if (extractYouTubeVideoId(pageUrl) != null) {
        runCatching {
          webView.evaluateJavascript(
            "if(window.__ofaScheduleYtInspect){window.__ofaScheduleYtInspect();}",
            null,
          )
        }
      }
      return
    }
    runCatching { webView.evaluateJavascript(YT_DOCUMENT_START_HOOK_JS, null) }
  }

  private fun injectAdblockCosmeticsAsync(webView: WebView, tabId: String, pageUrl: String) {
    if (tabId in mediaTeardownTabs) return
    ioScope.launch {
      val cosmetic = NativeRustBridge.safeAdblockCosmetic(pageUrl)
      if (!cosmetic.enabled) return@launch

      val cssText =
        if (cosmetic.hideSelectors.isNotEmpty()) {
          cosmetic.hideSelectors.joinToString(",") + "{display:none!important;}"
        } else {
          ""
        }
      val scriptlet = cosmetic.injectedScript
      if (cssText.isEmpty() && scriptlet.isEmpty()) return@launch

      val jsBuilder = StringBuilder("(function(){try{")
      if (cssText.isNotEmpty()) {
        val quotedCss = JSONObject.quote(cssText)
        jsBuilder.append(
          "var id='__ofa_adblock_css';var el=document.getElementById(id);" +
            "if(!el){el=document.createElement('style');el.id=id;(document.head||document.documentElement).appendChild(el);}" +
            "el.textContent=$quotedCss;"
        )
      }
      if (scriptlet.isNotEmpty()) {
        jsBuilder.append(scriptlet).append(";")
      }
      jsBuilder.append("}catch(_e){}})();")

      val finalJs = jsBuilder.toString()
      mainHandler.post {
        if (tabId !in mediaTeardownTabs) {
          runCatching { webView.evaluateJavascript(finalJs, null) }
        }
      }
    }
  }

  private fun triggerJsBlobCapture(
    webView: WebView,
    blobOrDataUrl: String,
    suggestedName: String,
    mimeType: String,
  ) {
    val qUrl = JSONObject.quote(blobOrDataUrl)
    val qName = JSONObject.quote(suggestedName)
    val qMime = JSONObject.quote(mimeType)
    val js =
      """
      (function(){
        try {
          var u = $qUrl, fn = $qName, mt = $qMime;
          if (u.indexOf('data:') === 0) {
            var comma = u.indexOf(',');
            if (comma > 0 && window.$JS_BRIDGE_NAME) {
              window.$JS_BRIDGE_NAME.onBlobDownloaded(u.slice(comma + 1), fn, mt);
            }
            return;
          }
          fetch(u).then(function(r){ return r.blob(); }).then(function(b){
            var rd = new FileReader();
            rd.onloadend = function(){
              var res = rd.result || '';
              var idx = res.indexOf(',');
              if (idx > 0 && window.$JS_BRIDGE_NAME) {
                window.$JS_BRIDGE_NAME.onBlobDownloaded(res.slice(idx + 1), fn, b.type || mt);
              }
            };
            rd.readAsDataURL(b);
          }).catch(function(){});
        } catch (_e) {}
      })();
      """.trimIndent()
    mainHandler.post {
      runCatching { webView.evaluateJavascript(js, null) }
    }
  }

  private fun shouldAcceptDownloadStart(canonicalUrl: String): Boolean {
    val nowMs = SystemClock.uptimeMillis()
    val prevMs = lastDownloadStartMsByKey.put(canonicalUrl, nowMs)
    if (lastDownloadStartMsByKey.size > MAX_DOWNLOAD_DEBOUNCE_ENTRIES) {
      val cutoff = nowMs - (DOWNLOAD_START_DEBOUNCE_MS * 2L)
      lastDownloadStartMsByKey.entries.removeIf { it.value < cutoff }
    }
    return prevMs == null || (nowMs - prevMs) >= DOWNLOAD_START_DEBOUNCE_MS
  }

  /**
   * Pure header/URL passive asset recorder safe for Chromium's `Chrome_IOThread`.
   * Performs ZERO `WebView` or `CookieManager` method calls.
   */
  private fun recordSniffedBrowserAsset(
    tabId: String,
    reqUrl: String,
    pageUrl: String,
    reqHeaders: Map<String, String>,
  ) {
    val dedupKey = canonicalizeMediaUrl(reqUrl)
    if (dedupKey.isEmpty()) return
    val referer =
      findHeaderIgnoreCase(reqHeaders, "Referer")
        ?: pageUrl.takeIf { it.isNotBlank() }
        ?: activeTabUrl
    val userAgent =
      findHeaderIgnoreCase(reqHeaders, "User-Agent")
        ?: lastUserAgentByTab[tabId]?.takeIf { it.isNotBlank() }
        ?: activeTabUserAgent
    val mimeHint = inferMimeHintFromRequest(reqUrl, reqHeaders)
    val filenameHint = inferFilenameHintFromUrl(reqUrl)
    val nowMs = System.currentTimeMillis()
    val list = sniffedAssetsByTab.getOrPut(tabId) { CopyOnWriteArrayList() }
    var isNewEntry = false
    var updatedSize = 0
    synchronized(list) {
      val existingIdx = list.indexOfFirst { canonicalizeMediaUrl(it.url) == dedupKey }
      if (existingIdx >= 0) {
        val prev = list[existingIdx]
        list.removeAt(existingIdx)
        list.add(
          SniffedBrowserAsset(
            url = reqUrl,
            referer = referer.ifBlank { prev.referer },
            userAgent = userAgent.ifBlank { prev.userAgent },
            mimeHint = mimeHint ?: prev.mimeHint,
            filenameHint = filenameHint ?: prev.filenameHint,
            timestampMs = nowMs,
          )
        )
      } else {
        isNewEntry = true
        while (list.size >= MAX_SNIFFED_ASSETS_PER_TAB) {
          list.removeAt(0)
        }
        list.add(
          SniffedBrowserAsset(
            url = reqUrl,
            referer = referer,
            userAgent = userAgent,
            mimeHint = mimeHint,
            filenameHint = filenameHint,
            timestampMs = nowMs,
          )
        )
      }
      updatedSize = list.size
    }
    if (isNewEntry && !isSniffableGenericMediaUrl(reqUrl)) {
      mainHandler.post {
        updateTab(tabId) { tab ->
          tab.copy(
            sniffedMediaCount = maxOf(tab.sniffedMediaCount, updatedSize),
            sniffedRevision = tab.sniffedRevision + 1,
          )
        }
      }
    }
  }

  private fun recordSniffedGenericMedia(
    tabId: String,
    reqUrl: String,
    reqHeaders: Map<String, String>,
  ) {
    // Extract full total size after '/' from Content-Range BEFORE stripping poisoned headers.
    val contentRangeTotal =
      parseContentRangeTotalBytes(findHeaderIgnoreCase(reqHeaders, "Content-Range"))
    val cleanHeaders = sanitizeMediaRequestHeaders(reqHeaders)
    val dedupKey = canonicalizeMediaUrl(reqUrl)
    val pageUrl = lastPageUrlByTab[tabId].orEmpty()

    val freshReferer = findHeaderIgnoreCase(cleanHeaders, "Referer")
    val freshOrigin = findHeaderIgnoreCase(cleanHeaders, "Origin")
    val freshUserAgent = findHeaderIgnoreCase(cleanHeaders, "User-Agent")
    val freshCookie = findHeaderIgnoreCase(cleanHeaders, "Cookie")

    val shouldNotify: Boolean
    val updatedCount: Int
    val isNewEntry: Boolean
    val bestTotal: Long
    val resolvedHeaders: Map<String, String>
    synchronized(sniffedLock) {
      val map = sniffedEntriesByTab[tabId] ?: return
      val sizeMap = sniffedTotalBytesByTab.getOrPut(tabId) { LinkedHashMap() }
      val prev = map[dedupKey]
      if (prev == null && map.size >= MAX_SNIFFED_ENTRIES_PER_TAB) return

      val referer = freshReferer ?: prev?.referer ?: pageUrl.takeIf { it.isNotBlank() }
      val origin = freshOrigin ?: prev?.origin ?: extractOrigin(referer)
      val userAgent =
        freshUserAgent ?: prev?.userAgent ?: resolveCleanChromeUserAgent(dedupKey, currentSettings)
      val cookie =
        freshCookie
          ?: prev?.cookie
          ?: runCatching { CookieManager.getInstance().getCookie(dedupKey) }.getOrNull()
            ?.takeIf { it.isNotBlank() }

      val entry =
        SniffedMediaInputDto(
          url = dedupKey,
          mimeType = prev?.mimeType,
          referer = referer,
          origin = origin,
          cookie = cookie,
          userAgent = userAgent,
        )
      map[dedupKey] = entry
      isNewEntry = prev == null
      val prevTotal = sizeMap[dedupKey] ?: 0L
      bestTotal = maxOf(prevTotal, contentRangeTotal)
      if (bestTotal > 0L) {
        sizeMap[dedupKey] = bestTotal
      }
      updatedCount = map.size
      shouldNotify = isNewEntry || bestTotal > prevTotal
      resolvedHeaders =
        sanitizeMediaRequestHeaders(
          buildMap {
            if (!cookie.isNullOrBlank()) put("Cookie", cookie)
            if (!referer.isNullOrBlank()) put("Referer", referer)
            if (!origin.isNullOrBlank()) put("Origin", origin)
            if (!userAgent.isNullOrBlank()) put("User-Agent", userAgent)
            findHeaderIgnoreCase(cleanHeaders, "Accept")?.let { put("Accept", it) }
          }
        )
    }

    if (shouldNotify) {
      mainHandler.post {
        updateTab(tabId) { tab ->
          val matchesDetected =
            tab.detectedDownloadUrl != null &&
              canonicalizeMediaUrl(tab.detectedDownloadUrl) == dedupKey
          tab.copy(
            sniffedMediaCount = updatedCount,
            sniffedRevision = if (isNewEntry) tab.sniffedRevision + 1 else tab.sniffedRevision,
            detectedDownloadContentLength =
              if (matchesDetected && bestTotal > 0L) {
                maxOf(tab.detectedDownloadContentLength, bestTotal)
              } else {
                tab.detectedDownloadContentLength
              },
            detectedDownloadHeaders =
              if (matchesDetected) resolvedHeaders else tab.detectedDownloadHeaders,
          )
        }
      }
    }
  }

  private inner class BrowserJsBridge(private val tabId: String) {
    @JavascriptInterface
    fun onUrlChanged(newUrl: String?) {
      val trimmed = newUrl?.trim().orEmpty()
      if (trimmed.isEmpty() || trimmed.length > MAX_URL_CHARS) return
      if (!trimmed.startsWith("http://") && !trimmed.startsWith("https://")) return
      val prevUrl = lastPageUrlByTab[tabId].orEmpty()
      if (trimmed == prevUrl) return
      val sameLogical = isSameLogicalPage(prevUrl, trimmed)
      lastPageUrlByTab[tabId] = trimmed
      if (!sameLogical) {
        clearTabSniffedMedia(tabId)
      }
      val retainedCount = getSniffedCount(tabId)
      val ytVid = extractYouTubeVideoId(trimmed)
      mainHandler.post {
        val wv = webViews[tabId]
        updateTab(tabId) {
          it.copy(
            url = trimmed,
            isHomePage = false,
            canGoBack = wv?.canGoBack() ?: it.canGoBack,
            canGoForward = wv?.canGoForward() ?: it.canGoForward,
            sniffedMediaCount = retainedCount,
            sniffedRevision = if (!sameLogical || retainedCount == 0) 0 else it.sniffedRevision,
            youtubeVideoId = ytVid,
            detectedDownloadUrl = if (!sameLogical) null else it.detectedDownloadUrl,
            detectedDownloadFileName = if (!sameLogical) null else it.detectedDownloadFileName,
            detectedDownloadMimeType = if (!sameLogical) null else it.detectedDownloadMimeType,
            detectedDownloadContentLength = if (!sameLogical) 0L else it.detectedDownloadContentLength,
            detectedDownloadHeaders = if (!sameLogical) emptyMap() else it.detectedDownloadHeaders,
          )
        }
        if (wv != null && isYouTubeUrl(trimmed)) {
          injectYouTubePlayerHook(wv, tabId, trimmed)
        }
      }
    }

    @JavascriptInterface
    fun setPageScrollTopZero(isAtTop: Boolean) {
      val wv = webViews[tabId] ?: return
      wv.pageScrollTopZero = isAtTop
      if (!isAtTop) {
        wv.cancelPullRefreshGesture()
      }
      val cur = _state.value.tabs.firstOrNull { it.id == tabId }
      if (cur != null && cur.isAtTop != isAtTop) {
        mainHandler.post {
          updateTab(tabId) { it.copy(isAtTop = isAtTop && (wv.scrollY <= 0)) }
        }
      }
    }

    @JavascriptInterface
    fun onBlobDownloaded(base64Payload: String?, rawFileName: String?, mimeType: String?) {
      val payload = base64Payload ?: return
      if (payload.isEmpty() || payload.length > MAX_BLOB_BASE64_CHARS) return
      val safeName = sanitizeFileName(rawFileName.orEmpty())
      ioScope.launch {
        runCatching {
          val decoded = Base64.decode(payload, Base64.DEFAULT)
          val baseDir = File(currentSettings.defaultDownloadDir).apply { mkdirs() }
          val canonicalBase = baseDir.canonicalFile
          var target = File(canonicalBase, safeName).canonicalFile
          if (!target.path.startsWith(canonicalBase.path + File.separator)) {
            target =
              File(canonicalBase, "download_${System.currentTimeMillis()}.bin").canonicalFile
          }
          FileOutputStream(target).use { out ->
            out.write(decoded)
            out.fd.sync()
          }
          mainHandler.post {
            hostCallbacks?.onBlobSaved(target.name, target.absolutePath)
          }
        }.onFailure { err ->
          Log.w(TAG, "Failed saving Blob download '$safeName' ($mimeType): ${err.message}")
        }
      }
    }
  }

  /**
   * Dedicated surgical `@JavascriptInterface` registered as `"OneForAllYtHook"` for instant (< 0.3s)
   * YouTube `playerResponse` capture strictly on active watch/shorts/live pages.
   * Hover/inline previews on `/results`, `/feed`, or home feed are ignored.
   */
  private inner class OneForAllYtHook(private val tabId: String) {
    @Keep
    @JavascriptInterface
    fun onPlayerResponse(
      videoId: String?,
      webpageUrl: String?,
      playerResponseJson: String?,
    ) {
      val cleanJson = playerResponseJson?.trim().orEmpty()
      if (cleanJson.isEmpty() || cleanJson.length > MAX_PLAYER_RESPONSE_CHARS) return
      val activeTabUrl = lastPageUrlByTab[tabId].orEmpty()
      if (!isWatchOrShortsVideoUrl(activeTabUrl)) return
      val activeVid = extractYouTubeVideoId(activeTabUrl) ?: return

      val cleanPageUrl =
        webpageUrl?.trim()?.takeIf { it.startsWith("http://") || it.startsWith("https://") }
      if (cleanPageUrl != null && !isWatchOrShortsVideoUrl(cleanPageUrl)) return

      val cleanVid =
        videoId?.trim()?.takeIf { it.length in 6..20 }
          ?: cleanPageUrl?.let(::extractYouTubeVideoId)?.takeIf { it.length in 6..20 }
          ?: return
      // Strict watch-only guard: discard any hover/feed preview whose videoId differs from the active URL.
      if (cleanVid != activeVid) return

      val canonicalUrl = cleanPageUrl ?: "https://www.youtube.com/watch?v=$cleanVid"

      ioScope.launch {
        val parsedMeta =
          runCatching {
            val root = JSONObject(cleanJson)
            val visitor = root.optJSONObject("responseContext")?.optString("visitorData").orEmpty().trim()
            val sidPot =
              root.optJSONObject("serviceIntegrityDimensions")?.optString("poToken").orEmpty().trim()
                .ifEmpty { root.optString("poToken").trim() }
            val playerJsUrl = root.optString("playerJsUrl").trim()
            val adaptiveCount =
              root.optJSONObject("streamingData")?.optJSONArray("adaptiveFormats")?.length() ?: 0
            Triple(visitor, sidPot, playerJsUrl to adaptiveCount)
          }.getOrNull()
        val visitorData = parsedMeta?.first.orEmpty()
        val embeddedPot = parsedMeta?.second.orEmpty()
        val playerJsUrl = parsedMeta?.third?.first.orEmpty()
        val adaptiveCount = parsedMeta?.third?.second ?: 0
        if (embeddedPot.length >= MIN_PO_TOKEN_LENGTH) {
          recordCapturedPoToken(
            videoId = cleanVid,
            poToken = embeddedPot,
            visitorData = visitorData,
            source = "js_player_resp",
          )
        } else if (visitorData.isNotBlank()) {
          dispatchYoutubeSessionUpdate(
            videoId = cleanVid,
            visitorData = visitorData,
            poToken = "",
            source = "js_player_resp",
          )
        }
        if (playerJsUrl.isNotBlank() || adaptiveCount > 0) {
          Log.i(
            TAG,
            "Captured WebView playerResponse (vid=$cleanVid, adaptive=$adaptiveCount, hasPlayerJs=${playerJsUrl.isNotBlank()})",
          )
        }
        val preview =
          if (NativeRustBridge.isLoaded) {
            NativeRustBridge.safeIngestBrowserYouTubePlayerJson(
              videoId = cleanVid,
              webpageUrl = canonicalUrl,
              playerResponseJson = cleanJson,
            )
          } else {
            null
          }
        _youtubePlayerCaptures.tryEmit(
          YouTubePlayerCapture(
            videoId = cleanVid,
            webpageUrl = canonicalUrl,
            playerResponseJson = cleanJson,
            ingestedPreview = preview,
          )
        )
      }
    }

    /** Logs the SABR source once per new token, then follows the normal session-token path. */
    @Keep
    @JavascriptInterface
    fun onSabrPoToken(
      videoId: String?,
      visitorData: String?,
      poToken: String?,
    ) {
      val cleanPot = poToken?.trim().orEmpty()
      if (cleanPot.length !in MIN_SABR_PO_TOKEN_CHARS..MAX_SABR_PO_TOKEN_CHARS) return
      val pageUrl = lastPageUrlByTab[tabId].orEmpty().ifBlank { this@BrowserTabManager.activeTabUrl }
      val urlVid = extractYouTubeVideoId(pageUrl)
      val cleanVid = videoId?.trim()?.takeIf { it.length in 6..20 } ?: urlVid.orEmpty()
      if (isWatchOrShortsVideoUrl(pageUrl) && urlVid != null && cleanVid != urlVid) return
      val logKey = cleanVid.ifEmpty { "unknown" }
      if (lastLoggedPoTokenByVid.put(logKey, cleanPot) != cleanPot) {
        Log.i(
          TAG,
          "Captured WebView poToken (source=sabr_proto_19_2, vid=$logKey, len=${cleanPot.length})",
        )
      }
      onSessionTokens(cleanVid, visitorData, cleanPot)
    }

    @Keep
    @JavascriptInterface
    fun onSessionTokens(
      videoId: String?,
      visitorData: String?,
      poToken: String?,
    ) {
      val cleanPot = poToken?.trim().orEmpty().takeIf { it.length in MIN_PO_TOKEN_LENGTH..1024 }.orEmpty()
      val cleanVisitor = visitorData?.trim().orEmpty().take(512)
      if (cleanPot.isEmpty() && cleanVisitor.isEmpty()) return

      val activeTabUrl =
        lastPageUrlByTab[tabId].orEmpty().ifBlank { this@BrowserTabManager.activeTabUrl }
      val urlVid = extractYouTubeVideoId(activeTabUrl)
      val cleanVid = videoId?.trim()?.takeIf { it.length in 6..20 } ?: urlVid.orEmpty()

      if (cleanVisitor.isNotEmpty()) {
        cachedVisitorData.set(cleanVisitor)
        latestYtVisitorData[GLOBAL_VISITOR_KEY] = cleanVisitor
        if (cleanVid.isNotEmpty()) {
          latestYtVisitorData[cleanVid] = cleanVisitor
        }
      }

      if (cleanVid.isEmpty()) {
        if (cleanPot.isNotEmpty()) {
          latestYoutubePoToken = cleanPot
          pendingGlobalPoToken.set(cleanPot)
        }
        return
      }

      // Guard against cross-video pollution when already watching a specific video.
      if (isWatchOrShortsVideoUrl(activeTabUrl) && urlVid != null && cleanVid != urlVid) {
        return
      }

      if (cleanPot.isNotEmpty()) {
        recordCapturedPoToken(
          videoId = cleanVid,
          poToken = cleanPot,
          visitorData = cleanVisitor,
          source = "js_session",
        )
        val reqUa =
          activeTabUserAgent
            .ifBlank { lastUserAgentByTab[tabId].orEmpty() }
            .ifBlank { resolveCleanChromeUserAgent(activeTabUrl, currentSettings) }
        ioScope.launch {
          NativeRustBridge.safeIngestLiveYoutubeStream(
            videoId = cleanVid,
            streamUrl = "pot://token/$cleanPot",
            userAgent = reqUa,
          )
        }
      } else if (cleanVisitor.isNotEmpty()) {
        dispatchYoutubeSessionUpdate(
          videoId = cleanVid,
          visitorData = cleanVisitor,
          poToken = "",
          source = "js_session",
        )
      }
    }

    @Keep
    @JavascriptInterface
    fun onYoutubePoToken(
      videoId: String?,
      poToken: String?,
    ) {
      val cleanPot = poToken?.trim().orEmpty()
      if (cleanPot.length < MIN_PO_TOKEN_LENGTH || cleanPot.length > 1024) return
      val activeTabUrl =
        lastPageUrlByTab[tabId].orEmpty().ifBlank { this@BrowserTabManager.activeTabUrl }
      val urlVid = extractYouTubeVideoId(activeTabUrl)
      val cleanVid = videoId?.trim()?.takeIf { it.length in 6..20 } ?: urlVid
      if (cleanVid == null) {
        latestYoutubePoToken = cleanPot
        pendingGlobalPoToken.set(cleanPot)
        return
      }
      if (isWatchOrShortsVideoUrl(activeTabUrl) && urlVid != null && cleanVid != urlVid) return

      recordCapturedPoToken(
        videoId = cleanVid,
        poToken = cleanPot,
        visitorData = "",
        source = "js_hook",
      )
      val reqUa =
        activeTabUserAgent
          .ifBlank { lastUserAgentByTab[tabId].orEmpty() }
          .ifBlank { resolveCleanChromeUserAgent(activeTabUrl, currentSettings) }
      ioScope.launch {
        NativeRustBridge.safeIngestLiveYoutubeStream(
          videoId = cleanVid,
          streamUrl = "pot://token/$cleanPot",
          userAgent = reqUa,
        )
      }
    }

    @Keep
    @JavascriptInterface
    fun onYoutubeLiveStream(
      videoId: String?,
      streamUrl: String?,
    ) {
      val cleanStreamUrl = streamUrl?.trim().orEmpty()
      if (
        cleanStreamUrl.isEmpty() ||
          (!cleanStreamUrl.startsWith("https://", ignoreCase = true) &&
            !cleanStreamUrl.startsWith("http://", ignoreCase = true)) ||
          !cleanStreamUrl.contains("googlevideo.com/videoplayback", ignoreCase = true)
      ) {
        return
      }
      val activeTabUrl = lastPageUrlByTab[tabId].orEmpty()
      val activeVid = extractYouTubeVideoId(activeTabUrl)
      val cleanVid = videoId?.trim()?.takeIf { it.length in 6..20 } ?: activeVid
      val pot = extractPotParam(runCatching { Uri.parse(cleanStreamUrl) }.getOrNull(), cleanStreamUrl)
      val hasPot = pot.length >= MIN_PO_TOKEN_LENGTH
      if (hasPot) {
        if (cleanVid != null && (activeVid == null || cleanVid == activeVid)) {
          recordCapturedPoToken(
            videoId = cleanVid,
            poToken = pot,
            visitorData = "",
            source = "js_gvs",
          )
        } else if (cleanVid == null) {
          latestYoutubePoToken = pot
          pendingGlobalPoToken.set(pot)
        }
      }
      if (!isWatchOrShortsVideoUrl(activeTabUrl) || activeVid == null || cleanVid != activeVid) return

      val parsedUri = runCatching { Uri.parse(cleanStreamUrl) }.getOrNull()
      val itag = runCatching { parsedUri?.getQueryParameter("itag") }.getOrNull().orEmpty().trim()
      val expire = runCatching { parsedUri?.getQueryParameter("expire") }.getOrNull().orEmpty()
      val isUsefulItag = itag.isNotEmpty() && !cleanStreamUrl.contains("ump=1", ignoreCase = true)
      // Drop empty-itag, empty-pot SABR/UMP multiplexed requests quietly without JNI or log noise.
      if (!hasPot && !isUsefulItag) return
      val liveKey = "$cleanVid|$itag|${pot.take(12)}"
      val liveSig = "$pot|$expire"
      if (lastIngestedLiveStreamByKey.put(liveKey, liveSig) != liveSig) {
        val reqUa =
          activeTabUserAgent
            .ifBlank { lastUserAgentByTab[tabId].orEmpty() }
            .ifBlank { resolveCleanChromeUserAgent(activeTabUrl, currentSettings) }
        ioScope.launch {
          Log.i(TAG, "Captured live GVS stream (vid=$cleanVid, itag=$itag, hasPot=$hasPot)")
          NativeRustBridge.safeIngestLiveYoutubeStream(
            videoId = cleanVid,
            streamUrl = cleanStreamUrl,
            userAgent = reqUa,
          )
        }
      }
    }

    @Keep
    @JavascriptInterface
    fun onPoTokenDetected(
      videoId: String?,
      poToken: String?,
      streamUrl: String?,
    ) {
      val cleanPot = poToken?.trim().orEmpty()
      if (cleanPot.length >= MIN_PO_TOKEN_LENGTH) {
        onYoutubePoToken(videoId = videoId, poToken = cleanPot)
      }
      val cleanStreamUrl = streamUrl?.trim().orEmpty()
      if (cleanStreamUrl.contains("googlevideo.com/videoplayback", ignoreCase = true)) {
        onYoutubeLiveStream(videoId = videoId, streamUrl = cleanStreamUrl)
      }
    }

    @Keep
    @JavascriptInterface
    fun onVideoPlaybackDiagnostic(
      videoId: String?,
      source: String?,
      method: String?,
      hasPotParam: Boolean,
      bodyLen: Int,
      streamId: String?,
      ei: String?,
      note: String?,
    ) {
      val activeTabUrl =
        lastPageUrlByTab[tabId].orEmpty().ifBlank { this@BrowserTabManager.activeTabUrl }
      val cleanVid =
        videoId?.trim()?.takeIf { it.length in 6..20 }
          ?: extractYouTubeVideoId(activeTabUrl)
          ?: cachedActiveYoutubeVideoId.get().takeIf { it.isNotBlank() }
          ?: "unknown"
      logVideoPlaybackDiagnosticOnce(
        videoId = cleanVid,
        source = source?.trim().orEmpty().ifEmpty { "js" },
        method = method?.trim().orEmpty().ifEmpty { "GET" },
        hasPotParam = hasPotParam,
        bodyLen = bodyLen,
        streamId = streamId?.trim().orEmpty(),
        ei = ei?.trim().orEmpty(),
        note = note?.trim().orEmpty(),
      )
    }
  }

  private fun isAdblockEnabledForPage(pageUrl: String): Boolean {
    if (!currentSettings.adblockGlobalEnabled) return false
    val domain = extractHostDomain(pageUrl)
    return domain.isEmpty() || domain !in currentSettings.adblockDisabledDomains
  }

  /**
   * Pure `Chrome_IOThread`-safe sniffer for YouTube `googlevideo.com/videoplayback` subresources.
   * Performs ZERO `WebView` or `CookieManager` method calls and deduplicates `pot=` logging.
   */
  private fun sniffYoutubeVideoPlaybackFromIntercept(
    tabId: String,
    pageUrl: String,
    reqUrl: String,
    request: WebResourceRequest,
    source: String = "intercept_gvs",
  ) {
    val pot = extractPotParam(request.url, reqUrl)
    val visitor =
      findRequestHeaderIgnoreCase(request.requestHeaders, "X-Goog-Visitor-Id")
        ?.trim()
        .orEmpty()
    if (visitor.isNotBlank()) {
      cachedVisitorData.set(visitor)
      latestYtVisitorData[GLOBAL_VISITOR_KEY] = visitor
    }
    val refererVid =
      findRequestHeaderIgnoreCase(request.requestHeaders, "Referer")?.let(::extractYouTubeVideoId)
    val ytVid =
      cachedActiveYoutubeVideoId.get().takeIf { it.isNotBlank() }
        ?: activeTabYoutubeVideoId.takeIf { it.isNotBlank() }
        ?: extractYouTubeVideoId(pageUrl)
        ?: refererVid
        ?: _currentYouTubeVideoId.value?.takeIf { it.isNotBlank() }
    if (ytVid == null) {
      if (pot.length >= MIN_PO_TOKEN_LENGTH) {
        latestYoutubePoToken = pot
        pendingGlobalPoToken.set(pot)
      }
      return
    }
    if (visitor.isNotBlank()) {
      latestYtVisitorData[ytVid] = visitor
    }

    if (pot.length >= MIN_PO_TOKEN_LENGTH) {
      recordCapturedPoToken(
        videoId = ytVid,
        poToken = pot,
        visitorData = visitor,
        source = source,
      )
    } else {
      val streamId = runCatching { request.url?.getQueryParameter("id") }.getOrNull().orEmpty().trim()
      val ei = runCatching { request.url?.getQueryParameter("ei") }.getOrNull().orEmpty().trim()
      logVideoPlaybackDiagnosticOnce(
        videoId = ytVid,
        source = source,
        method = request.method.orEmpty().ifBlank { "GET" },
        hasPotParam = false,
        bodyLen = -1,
        streamId = streamId,
        ei = ei,
        note = "no_pot_query",
      )
      if (visitor.isNotBlank()) {
        dispatchYoutubeSessionUpdate(
          videoId = ytVid,
          visitorData = visitor,
          poToken = "",
          source = source,
        )
      }
    }

    observeLiveYoutubePlaybackRequest(
      tabId = tabId,
      ytVid = ytVid,
      pageUrl = pageUrl,
      reqUrl = reqUrl,
      request = request,
      preParsedPot = pot,
      preParsedVisitor = visitor,
    )
  }

  private fun logVideoPlaybackDiagnosticOnce(
    videoId: String,
    source: String,
    method: String,
    hasPotParam: Boolean,
    bodyLen: Int,
    streamId: String,
    ei: String,
    note: String,
  ) {
    val cleanVid = videoId.trim().ifEmpty { "unknown" }
    // State 0 = unseen, 1 = header-only logged (bodyLen < 0), 2 = body-aware logged (bodyLen >= 0)
    val nextState = if (bodyLen >= 0) 2 else 1
    while (true) {
      val prevState = loggedVideoPlaybackDiagByVid[cleanVid] ?: 0
      if (prevState >= nextState) return
      val updated =
        if (prevState == 0) {
          loggedVideoPlaybackDiagByVid.putIfAbsent(cleanVid, nextState) == null
        } else {
          loggedVideoPlaybackDiagByVid.replace(cleanVid, prevState, nextState)
        }
      if (updated) break
    }
    if (loggedVideoPlaybackDiagByVid.size > 128) {
      loggedVideoPlaybackDiagByVid.clear()
      loggedVideoPlaybackDiagByVid[cleanVid] = nextState
    }
    val idPart = if (streamId.isNotEmpty()) ", id=${streamId.take(18)}" else ""
    val eiPart = if (ei.isNotEmpty()) ", ei=${ei.take(18)}" else ""
    val notePart = if (note.isNotEmpty()) ", note=${note.take(80)}" else ""
    Log.i(
      TAG,
      "videoplayback observed (vid=$cleanVid, src=$source, method=$method, hasPotParam=$hasPotParam, bodyLen=$bodyLen$idPart$eiPart$notePart)",
    )
  }

  /**
   * Pure `Chrome_IOThread`-safe sniffer for YouTube `/youtubei/v1/player` headers and `pot=`.
   * Caches `X-Goog-Visitor-Id` independently of `pot=` without clobbering any captured `poToken`.
   */
  private fun sniffYoutubePlayerHeadersFromIntercept(
    pageUrl: String,
    reqUrl: String,
    request: WebResourceRequest,
    source: String = "intercept_player",
  ) {
    val visitorHdr =
      findRequestHeaderIgnoreCase(request.requestHeaders, "X-Goog-Visitor-Id")?.trim().orEmpty()
    val queryPot = extractPotParam(request.url, reqUrl).takeIf { it.length >= MIN_PO_TOKEN_LENGTH }.orEmpty()
    if (visitorHdr.isBlank() && queryPot.isEmpty()) return

    if (visitorHdr.isNotBlank()) {
      cachedVisitorData.set(visitorHdr)
      latestYtVisitorData[GLOBAL_VISITOR_KEY] = visitorHdr
    }
    val refererVid =
      findRequestHeaderIgnoreCase(request.requestHeaders, "Referer")?.let(::extractYouTubeVideoId)
    val ytVid =
      cachedActiveYoutubeVideoId.get().takeIf { it.isNotBlank() }
        ?: activeTabYoutubeVideoId.takeIf { it.isNotBlank() }
        ?: extractYouTubeVideoId(pageUrl)
        ?: refererVid
        ?: _currentYouTubeVideoId.value?.takeIf { it.isNotBlank() }
    if (ytVid == null) {
      if (queryPot.isNotEmpty()) {
        latestYoutubePoToken = queryPot
        pendingGlobalPoToken.set(queryPot)
      }
      return
    }
    if (visitorHdr.isNotBlank()) {
      latestYtVisitorData[ytVid] = visitorHdr
    }
    if (queryPot.isNotEmpty()) {
      recordCapturedPoToken(
        videoId = ytVid,
        poToken = queryPot,
        visitorData = visitorHdr,
        source = source,
      )
    } else {
      dispatchYoutubeSessionUpdate(
        videoId = ytVid,
        visitorData = visitorHdr,
        poToken = "",
        source = source,
      )
    }
  }

  private fun observeLiveYoutubePlaybackRequest(
    tabId: String,
    ytVid: String,
    pageUrl: String,
    reqUrl: String,
    request: WebResourceRequest,
    preParsedPot: String = "",
    preParsedVisitor: String = "",
  ) {
    val parsedUri = request.url
    val pot = preParsedPot.ifEmpty { extractPotParam(parsedUri, reqUrl) }
    val itag = runCatching { parsedUri?.getQueryParameter("itag") }.getOrNull().orEmpty().trim()
    val expire = runCatching { parsedUri?.getQueryParameter("expire") }.getOrNull().orEmpty()
    val visitorHdr =
      preParsedVisitor.ifEmpty {
        findRequestHeaderIgnoreCase(request.requestHeaders, "X-Goog-Visitor-Id")?.trim().orEmpty()
      }
    val hasPot = pot.length >= MIN_PO_TOKEN_LENGTH
    val isUsefulItag = itag.isNotEmpty() && !reqUrl.contains("ump=1", ignoreCase = true)
    // Filter empty-itag, empty-pot SABR/UMP requests quietly (still return null in caller).
    if (!hasPot && !isUsefulItag) return
    val liveKey = "$ytVid|$itag|${pot.take(12)}"
    val liveSig = "$pot|$expire"
    if (lastIngestedLiveStreamByKey.put(liveKey, liveSig) != liveSig) {
      val reqUa =
        findRequestHeaderIgnoreCase(request.requestHeaders, "User-Agent")
          .orEmpty()
          .ifBlank { activeTabUserAgent }
          .ifBlank { lastUserAgentByTab[tabId].orEmpty() }
          .ifBlank { resolveCleanChromeUserAgent(pageUrl, currentSettings) }
      ioScope.launch {
        Log.i(TAG, "Captured live GVS stream (vid=$ytVid, itag=$itag, hasPot=$hasPot)")
        NativeRustBridge.safeIngestLiveYoutubeStream(
          videoId = ytVid,
          streamUrl = reqUrl,
          userAgent = reqUa,
        )
      }
    }
    if (hasPot) {
      recordCapturedPoToken(
        videoId = ytVid,
        poToken = pot,
        visitorData = visitorHdr,
        source = "intercept_gvs",
      )
    }
  }

  private fun recordCapturedPoToken(
    videoId: String,
    poToken: String,
    visitorData: String,
    source: String,
  ) {
    val cleanVid = videoId.trim()
    val cleanPot = poToken.trim()
    if (cleanVid.isEmpty() || cleanPot.length < MIN_PO_TOKEN_LENGTH) return
    latestYoutubePoToken = cleanPot
    lastInterceptedPot.set(cleanPot)
    lastJsPoTokenByVid[cleanVid] = cleanPot
    pendingGlobalPoToken.compareAndSet(cleanPot, "")
    val prevLogged = lastLoggedPoTokenByVid.put(cleanVid, cleanPot)
    if (prevLogged != cleanPot) {
      Log.i(TAG, "Captured WebView poToken (source=$source, vid=$cleanVid, len=${cleanPot.length})")
    }
    dispatchYoutubeSessionUpdate(
      videoId = cleanVid,
      visitorData = visitorData,
      poToken = cleanPot,
      source = source,
    )
  }

  private fun dispatchYoutubeSessionUpdate(
    videoId: String,
    visitorData: String,
    poToken: String,
    source: String = "session",
  ) {
    val cleanVid = videoId.trim()
    if (cleanVid.isEmpty()) return
    val cleanVisitor = visitorData.trim()
    val cleanPot = poToken.trim().takeIf { it.length >= MIN_PO_TOKEN_LENGTH }.orEmpty()
    if (cleanPot.isNotEmpty()) {
      latestYoutubePoToken = cleanPot
      lastJsPoTokenByVid[cleanVid] = cleanPot
      val prevLogged = lastLoggedPoTokenByVid.put(cleanVid, cleanPot)
      if (prevLogged != cleanPot) {
        Log.i(TAG, "Captured WebView poToken (source=$source, vid=$cleanVid, len=${cleanPot.length})")
      }
    }
    if (cleanVisitor.isNotEmpty()) {
      cachedVisitorData.set(cleanVisitor)
      latestYtVisitorData[GLOBAL_VISITOR_KEY] = cleanVisitor
      latestYtVisitorData[cleanVid] = cleanVisitor
    }
    val effectiveVisitor =
      cleanVisitor
        .ifEmpty { latestYtVisitorData[cleanVid].orEmpty() }
        .ifEmpty { cachedVisitorData.get() }
        .ifEmpty { latestYtVisitorData[GLOBAL_VISITOR_KEY].orEmpty() }
    val effectivePot = cleanPot.ifEmpty { lastJsPoTokenByVid[cleanVid].orEmpty() }
    if (effectiveVisitor.isEmpty() && effectivePot.isEmpty()) return
    ioScope.launch {
      runCatching {
        val cookies = CookieManager.getInstance().getCookie("https://www.youtube.com").orEmpty()
        cachedYoutubeCookies.set(cookies)
        val fullKey =
          SessionDispatchKey(
            videoId = cleanVid,
            visitorData = effectiveVisitor,
            poToken = effectivePot,
            cookiesHash = cookies.hashCode(),
          )
        if (lastDispatchedSessionRef.get() == fullKey || lastDispatchedSessionByVid[cleanVid] == fullKey) {
          return@launch
        }
        lastDispatchedSessionRef.set(fullKey)
        lastDispatchedSessionByVid[cleanVid] = fullKey
        if (lastDispatchedSessionByVid.size > 64) {
          lastDispatchedSessionByVid.clear()
          lastDispatchedSessionByVid[cleanVid] = fullKey
        }
        NativeRustBridge.safeUpdateYoutubeSession(
          videoId = cleanVid,
          visitorData = effectiveVisitor,
          poToken = effectivePot,
          cookies = cookies,
        )
      }.onFailure { err ->
        Log.w(TAG, "YouTube session token bridge failed for $cleanVid: ${err.message}")
      }
    }
  }

  private fun updateTab(tabId: String, transform: (BrowserTabState) -> BrowserTabState) {
    val cur = _state.value
    var changed = false
    val nextTabs =
      cur.tabs.map { tab ->
        if (tab.id == tabId) {
          changed = true
          transform(tab)
        } else {
          tab
        }
      }
    if (changed) {
      _state.value = cur.copy(tabs = nextTabs)
      if (cur.activeTabId == tabId) {
        syncActiveYouTubeFlows()
      }
    }
  }

  private fun syncActiveYouTubeFlows() {
    val active = _state.value.activeTab
    val url = active?.takeIf { !it.isHomePage }?.url.orEmpty()
    val vid = extractYouTubeVideoId(url)
    activeTabUrl = url
    val vidStr = vid.orEmpty()
    activeTabYoutubeVideoId = vidStr
    cachedActiveYoutubeVideoId.set(vidStr)
    active?.id?.let { activeId ->
      lastUserAgentByTab[activeId]?.takeIf { it.isNotBlank() }?.let { ua ->
        activeTabUserAgent = ua
      }
    }
    if (vid != null) {
      val pendingPot = pendingGlobalPoToken.getAndSet("")
      if (pendingPot.length >= MIN_PO_TOKEN_LENGTH) {
        recordCapturedPoToken(
          videoId = vid,
          poToken = pendingPot,
          visitorData = cachedVisitorData.get(),
          source = "pending_early",
        )
      }
      val canonical = "https://www.youtube.com/watch?v=$vid"
      if (_currentYouTubeVideoId.value != vid) {
        _currentYouTubeVideoId.value = vid
      }
      if (_currentYouTubeUrl.value != canonical) {
        _currentYouTubeUrl.value = canonical
      }
    } else {
      if (_currentYouTubeVideoId.value != null) {
        _currentYouTubeVideoId.value = null
      }
      if (_currentYouTubeUrl.value != null) {
        _currentYouTubeUrl.value = null
      }
    }
  }

  private fun destroyWebViewSafely(webView: WebView) {
    try {
      synchronized(docStartHookLock) { docStartHookWebViews.remove(webView) }
      runCatching { webView.visibility = View.INVISIBLE }
      runCatching { webView.stopLoading() }
      runCatching { webView.onPause() }
      runCatching { webView.webChromeClient = null }
      runCatching { webView.webViewClient = WebViewClient() }
      runCatching { webView.setDownloadListener(null) }
      runCatching { webView.setOnScrollChangeListener(null) }
      runCatching { webView.removeJavascriptInterface(JS_BRIDGE_NAME) }
      runCatching { webView.removeJavascriptInterface(YT_HOOK_BRIDGE_NAME) }
      runCatching { webView.clearHistory() }
      runCatching { (webView.parent as? ViewGroup)?.removeView(webView) }
      runCatching { webView.removeAllViews() }
    } finally {
      runCatching { webView.destroy() }
    }
  }

  companion object {
    private const val TAG = "BrowserTabManager"
    internal const val JS_BRIDGE_NAME = "OneForAllBridge"
    internal const val YT_HOOK_BRIDGE_NAME = "OneForAllYtHook"
    private const val MAX_URL_CHARS = 4096
    private const val MAX_PLAYER_RESPONSE_CHARS = 4_000_000
    private const val MAX_BLOB_BASE64_CHARS = 80 * 1024 * 1024 // ~60 MB decoded safeguard
    private const val MAX_SNIFFED_ENTRIES_PER_TAB = 64
    private const val MAX_SNIFFED_ASSETS_PER_TAB = 30
    private const val DOWNLOAD_START_DEBOUNCE_MS = 2000L
    private const val MAX_DOWNLOAD_DEBOUNCE_ENTRIES = 64
    private const val DEFERRED_PAUSE_TIMERS_MS = 250L
    private const val COOKIE_FLUSH_DEBOUNCE_MS = 1000L
    private const val ADBLOCK_TOGGLE_RELOAD_DELAY_MS = 60L

    private val POISONED_MEDIA_HEADERS =
      setOf("range", "if-range", "if-modified-since", "if-none-match", "content-range")
    private val SAFE_MEDIA_HEADERS =
      mapOf(
        "cookie" to "Cookie",
        "referer" to "Referer",
        "origin" to "Origin",
        "user-agent" to "User-Agent",
        "accept" to "Accept",
      )
    private val TRANSIENT_MEDIA_QUERY_PARAMS =
      setOf("range", "bytes", "start", "end", "t", "cb", "_", "cachebust")
    private val CONTENT_RANGE_TOTAL_REGEX =
      Regex("""bytes\s+(?:\d+-\d+|\*)/(\d+)""", RegexOption.IGNORE_CASE)
    private val POT_QUERY_FALLBACK_REGEX =
      Regex("""[?&;]pot=([^&#;]+)""", RegexOption.IGNORE_CASE)

    private fun extractPotParam(uri: Uri?, rawUrl: String): String {
      val parsed = runCatching { uri?.getQueryParameter("pot") }.getOrNull()?.trim()
      if (!parsed.isNullOrEmpty()) return parsed
      if (!rawUrl.contains("pot=", ignoreCase = true)) return ""
      val rawVal = POT_QUERY_FALLBACK_REGEX.find(rawUrl)?.groupValues?.getOrNull(1) ?: return ""
      return runCatching { java.net.URLDecoder.decode(rawVal, "UTF-8") }.getOrDefault(rawVal).trim()
    }

    private const val PAUSE_MEDIA_JS =
      "(function(){try{document.querySelectorAll('video,audio').forEach(function(e){try{e.pause();}catch(_){}});}catch(_){}})();"
    private const val TEARDOWN_MEDIA_BEFORE_RELOAD_JS =
      "(function(){try{document.querySelectorAll('video,audio').forEach(function(m){try{m.pause();m.removeAttribute('src');m.load();}catch(_){}});}catch(_){}})();"

    /**
     * Ultra-lightweight SPA URL observer injected across pages for address-bar sync without touching
     * `fetch` or `XMLHttpRequest` on non-YouTube websites.
     */
    private const val SPA_URL_OBSERVER_JS =
      """
      (function(){
        if (window.__ofaUrlHooked) {
          try {
            if (window.OneForAllBridge && location && location.href) {
              window.OneForAllBridge.onUrlChanged(location.href);
            }
          } catch (_e) {}
          return;
        }
        window.__ofaUrlHooked = true;
        var lastHref = '';
        function notify(){
          try {
            var h = location && location.href ? location.href : '';
            if (h && h !== lastHref) {
              lastHref = h;
              if (window.OneForAllBridge) window.OneForAllBridge.onUrlChanged(h);
              if (typeof window.__ofaScheduleYtInspect === 'function') {
                window.__ofaScheduleYtInspect();
              }
            }
          } catch (_e) {}
        }
        try {
          var origPush = history.pushState;
          if (typeof origPush === 'function') {
            history.pushState = function(){
              var r = origPush.apply(this, arguments);
              notify();
              return r;
            };
          }
          var origReplace = history.replaceState;
          if (typeof origReplace === 'function') {
            history.replaceState = function(){
              var r = origReplace.apply(this, arguments);
              notify();
              return r;
            };
          }
        } catch (_h) {}
        window.addEventListener('popstate', notify, true);
        window.addEventListener('hashchange', notify, true);
        window.addEventListener('yt-navigate-finish', notify, true);
        document.addEventListener('yt-navigate-finish', notify, true);
        notify();
      })();
      """

    /**
     * Passive scroll-top observer tracking both window scroll and inner scrollable containers
     * (e.g. YouTube/Reddit/SPA feeds) so pull-to-refresh only arms at the very top of the page.
     */
    private const val SCROLL_TOP_OBSERVER_JS =
      """
      (function(){
        if (window.__ofaScrollHooked) return;
        window.__ofaScrollHooked = true;
        var lastAtTop = null;
        var activeScrollContainer = null;
        var rafPending = false;
        function findScrollContainer(target){
          try {
            var el = target && target.nodeType === 1 ? target : null;
            while (el && el !== document.body && el !== document.documentElement) {
              if (el.scrollHeight > el.clientHeight + 4) {
                var st = window.getComputedStyle(el);
                var oy = st ? st.overflowY : '';
                if (oy === 'auto' || oy === 'scroll' || oy === 'overlay') {
                  return el;
                }
              }
              el = el.parentElement;
            }
          } catch (_e) {}
          return null;
        }
        function reportTop(){
          rafPending = false;
          try {
            if (!window.OneForAllBridge || typeof window.OneForAllBridge.setPageScrollTopZero !== 'function') return;
            var docTop = document.scrollingElement ? (document.scrollingElement.scrollTop || 0) : 0;
            var winTop = window.scrollY || window.pageYOffset || 0;
            var innerTop = activeScrollContainer ? (activeScrollContainer.scrollTop || 0) : 0;
            var atTop = winTop <= 1 && docTop <= 1 && innerTop <= 1;
            if (atTop !== lastAtTop) {
              lastAtTop = atTop;
              window.OneForAllBridge.setPageScrollTopZero(atTop);
            }
          } catch (_e) {}
        }
        function scheduleReport(){
          if (rafPending) return;
          rafPending = true;
          if (typeof requestAnimationFrame === 'function') {
            requestAnimationFrame(reportTop);
          } else {
            reportTop();
          }
        }
        window.addEventListener('touchstart', function(ev){
          activeScrollContainer = findScrollContainer(ev && ev.target);
          lastAtTop = null;
          reportTop();
        }, { passive: true, capture: true });
        window.addEventListener('scroll', scheduleReport, { passive: true, capture: true });
        document.addEventListener('scroll', scheduleReport, { passive: true, capture: true });
        reportTop();
      })();
      """

    private val YT_DOCUMENT_START_ORIGINS =
      setOf(
        "https://m.youtube.com",
        "https://www.youtube.com",
        "https://music.youtube.com",
      )

    /**
     * Document-start YouTube hook injected BEFORE `base.js` executes via
     * `WebViewCompat.addDocumentStartJavaScript` (with idempotent `onPageStarted` fallback).
     * 1) Wraps `window.fetch`, `XMLHttpRequest.prototype.open`/`send`, and `Response.prototype.json`
     *    inside `try/catch` without altering arguments, `this`, or return values.
     * 2) Request hook on `/youtubei/v1/player`: extracts `serviceIntegrityDimensions.poToken`,
     *    `context.client.visitorData`, and `videoId` from JSON bodies (`string`, `ArrayBuffer`,
     *    typed arrays, `Request.clone().text()`).
     * 3) Request hook on `googlevideo.com/videoplayback`: extracts `pot=` query param even on
     *    `POST` SABR/UMP requests.
     * 4) Response hook on `/youtubei/v1/player`: asynchronously clones and forwards `videoDetails`,
     *    raw `streamingData` (`formats` + `adaptiveFormats`), `ytcfg.get('PLAYER_JS_URL')`,
     *    `ytcfg.get('STS')`, and `ytcfg.get('VISITOR_DATA')` into `OneForAllYtHook.onPlayerResponse`.
     * 5) Checks `ytcfg.get('PO_TOKEN')`, `WEB_PLAYER_CONTEXT_CONFIGS`, `ytInitialPlayerResponse`,
     *    and buffered `PerformanceObserver` resource entries as backup.
     */
    private const val YT_DOCUMENT_START_HOOK_JS =
      """
      (function(){
        try {
          var host = (location && location.hostname ? location.hostname : '').toLowerCase();
          if (!/(?:^|\.)(youtube\.com|youtu\.be)$/.test(host)) return;
        } catch (_hostErr) { return; }
        if (!window.__ofaSentYtVids) {
          window.__ofaSentYtVids = Object.create(null);
        }
        if (!window.__ofaSentPoTokens) {
          window.__ofaSentPoTokens = Object.create(null);
        }
        if (!window.__ofaSentLiveStreams) {
          window.__ofaSentLiveStreams = Object.create(null);
        }
        if (!window.__ofaSabrPotByVid) {
          window.__ofaSabrPotByVid = Object.create(null);
        }
        if (!window.__ofaPlayerJsRetryByVid) {
          window.__ofaPlayerJsRetryByVid = Object.create(null);
        }
        if (!window.__ofaPotCapturedByVid) {
          window.__ofaPotCapturedByVid = Object.create(null);
        }
        if (!window.__ofaVideoPlaybackDiagSent) {
          window.__ofaVideoPlaybackDiagSent = Object.create(null);
        }
        if (!window.__ofaPerfPotTimers) {
          window.__ofaPerfPotTimers = [];
        }
        function extractWatchVid(href){
          try {
            var u = new URL(href);
            var h = (u.hostname || '').toLowerCase();
            var p = (u.pathname || '').split('/').filter(Boolean);
            if (h === 'youtu.be' || h === 'www.youtu.be') {
              return p.length > 0 ? p[0] : '';
            }
            if (p.length > 0 && p[0] === 'watch') {
              var v = u.searchParams.get('v');
              return v ? v : '';
            }
            if (p.length >= 2 && (p[0] === 'shorts' || p[0] === 'live')) {
              return p[1];
            }
          } catch (_e) {}
          return '';
        }
        function readYtCfg(key){
          try {
            if (window.ytcfg) {
              if (typeof window.ytcfg.get === 'function') {
                var val = window.ytcfg.get(key);
                if (val !== undefined && val !== null && val !== '') return val;
              }
              if (window.ytcfg.data_ && window.ytcfg.data_[key] !== undefined && window.ytcfg.data_[key] !== null) {
                return window.ytcfg.data_[key];
              }
            }
          } catch (_ycg) {}
          return '';
        }
        function readVisitorData(obj){
          try {
            if (obj && typeof obj === 'object') {
              if (obj.responseContext && typeof obj.responseContext.visitorData === 'string' && obj.responseContext.visitorData) {
                return obj.responseContext.visitorData;
              }
              if (obj.context && obj.context.client && typeof obj.context.client.visitorData === 'string' && obj.context.client.visitorData) {
                return obj.context.client.visitorData;
              }
              if (obj.playerResponse && obj.playerResponse.responseContext && typeof obj.playerResponse.responseContext.visitorData === 'string' && obj.playerResponse.responseContext.visitorData) {
                return obj.playerResponse.responseContext.visitorData;
              }
            }
            var cfgVd = readYtCfg('VISITOR_DATA');
            if (typeof cfgVd === 'string' && cfgVd) return cfgVd;
          } catch (_rv) {}
          return '';
        }
        function absolutePlayerJsUrl(raw){
          try {
            if (typeof raw !== 'string' || raw.indexOf('/s/player/') === -1) return '';
            var u = new URL(raw, 'https://www.youtube.com/');
            if (u.protocol !== 'https:') return '';
            if (u.hostname !== 'www.youtube.com' && u.hostname !== 'm.youtube.com') return '';
            return u.href;
          } catch (_au) {}
          return '';
        }
        function readPlayerJsUrl(){
          try {
            var direct = absolutePlayerJsUrl(readYtCfg('PLAYER_JS_URL'));
            if (direct) return direct;
            var scripts = document.getElementsByTagName('script');
            for (var i = 0; i < scripts.length; i++) {
              var src = scripts[i] && scripts[i].src;
              if (typeof src === 'string' && src.indexOf('base.js') !== -1) {
                var fromTag = absolutePlayerJsUrl(src);
                if (fromTag) return fromTag;
              }
            }
            var cfgMap = readYtCfg('WEB_PLAYER_CONTEXT_CONFIGS');
            if (cfgMap && typeof cfgMap === 'object') {
              var keys = Object.keys(cfgMap);
              for (var k = 0; k < keys.length; k++) {
                var fromCfg = absolutePlayerJsUrl(cfgMap[keys[k]] && cfgMap[keys[k]].jsUrl);
                if (fromCfg) return fromCfg;
              }
            }
          } catch (_pj) {}
          return '';
        }
        function readSts(){
          try {
            var sts = readYtCfg('STS');
            if (sts !== '' && sts !== null && sts !== undefined) return sts;
            var cfgMap = readYtCfg('WEB_PLAYER_CONTEXT_CONFIGS');
            if (cfgMap && typeof cfgMap === 'object') {
              var keys = Object.keys(cfgMap);
              for (var i = 0; i < keys.length; i++) {
                var e = cfgMap[keys[i]];
                if (e && (e.signatureTimestamp || e.sts)) {
                  return e.signatureTimestamp || e.sts;
                }
              }
            }
          } catch (_st) {}
          return '';
        }
        function projectFormatEntry(f){
          if (!f || typeof f !== 'object') return null;
          var out = {};
          if (f.itag !== undefined) out.itag = f.itag;
          if (typeof f.url === 'string' && f.url) out.url = f.url;
          if (typeof f.signatureCipher === 'string' && f.signatureCipher) out.signatureCipher = f.signatureCipher;
          if (typeof f.cipher === 'string' && f.cipher) out.cipher = f.cipher;
          if (typeof f.mimeType === 'string' && f.mimeType) out.mimeType = f.mimeType;
          if (f.contentLength !== undefined) out.contentLength = f.contentLength;
          if (f.bitrate !== undefined) out.bitrate = f.bitrate;
          if (f.averageBitrate !== undefined) out.averageBitrate = f.averageBitrate;
          if (f.width !== undefined) out.width = f.width;
          if (f.height !== undefined) out.height = f.height;
          if (f.fps !== undefined) out.fps = f.fps;
          if (typeof f.qualityLabel === 'string' && f.qualityLabel) out.qualityLabel = f.qualityLabel;
          if (typeof f.audioQuality === 'string' && f.audioQuality) out.audioQuality = f.audioQuality;
          if (f.audioTrack && typeof f.audioTrack === 'object') out.audioTrack = f.audioTrack;
          if (Array.isArray(f.drmFamilies) && f.drmFamilies.length > 0) out.drmFamilies = f.drmFamilies;
          return out;
        }
        function projectFormatArray(arr){
          if (!Array.isArray(arr)) return [];
          var out = [];
          for (var i = 0; i < arr.length; i++) {
            var p = projectFormatEntry(arr[i]);
            if (p) out.push(p);
          }
          return out;
        }
        function emitSessionTokens(optVid, visitorData, poToken){
          try {
            var hook = window.OneForAllYtHook;
            if (!hook) return;
            var cleanPot = (typeof poToken === 'string') ? poToken.trim() : '';
            var cleanVd = (typeof visitorData === 'string') ? visitorData.trim() : '';
            if (!cleanVd) cleanVd = readVisitorData(null);
            if ((!cleanPot || cleanPot.length < 16) && !cleanVd) return;
            var pageVid = extractWatchVid(location && location.href ? location.href : '');
            var targetVid = (typeof optVid === 'string' && optVid.trim().length >= 6) ? optVid.trim() : pageVid;
            if (pageVid && targetVid && targetVid !== pageVid) return;
            if (!targetVid) targetVid = '';
            if (cleanPot && cleanPot.length >= 16) {
              if (targetVid) window.__ofaPotCapturedByVid[targetVid] = true;
              var potKey = targetVid + '|' + cleanPot;
              if (window.__ofaLastPot === cleanPot && window.__ofaSentPoTokens[potKey]) {
                return;
              }
              window.__ofaLastPot = cleanPot;
              window.__ofaSentPoTokens[potKey] = true;
              if (typeof hook.onSessionTokens === 'function') {
                hook.onSessionTokens(targetVid, cleanVd, cleanPot);
              } else if (typeof hook.onYoutubePoToken === 'function') {
                hook.onYoutubePoToken(targetVid, cleanPot);
              } else if (typeof hook.onPoTokenDetected === 'function') {
                hook.onPoTokenDetected(targetVid, cleanPot, '');
              }
            } else if (cleanVd && targetVid) {
              var vdKey = targetVid + '|' + cleanVd;
              if (window.__ofaLastVisitorKey === vdKey) return;
              window.__ofaLastVisitorKey = vdKey;
              if (typeof hook.onSessionTokens === 'function') {
                hook.onSessionTokens(targetVid, cleanVd, '');
              }
            }
          } catch (_stErr) {}
        }
        function emitPlayerObj(rawObj){
          try {
            if (!window.OneForAllYtHook || typeof window.OneForAllYtHook.onPlayerResponse !== 'function') return false;
            var href = location && location.href ? location.href : '';
            var pageVid = extractWatchVid(href);
            // Strict watch-only gate: never forward responses from /results, /feed, or home page.
            if (!pageVid) return false;
            var pr = (rawObj && rawObj.playerResponse) ? rawObj.playerResponse : rawObj;
            if (!pr || !pr.streamingData) return false;
            var adaptiveRaw = Array.isArray(pr.streamingData.adaptiveFormats) ? pr.streamingData.adaptiveFormats : [];
            var progRaw = Array.isArray(pr.streamingData.formats) ? pr.streamingData.formats : [];
            if (adaptiveRaw.length === 0 && progRaw.length === 0) return false;
            var prVid = (pr.videoDetails && pr.videoDetails.videoId) ? String(pr.videoDetails.videoId) : '';
            if (!prVid || prVid !== pageVid) return false;
            var vd = readVisitorData(rawObj) || readVisitorData(pr);
            var playerJsUrl = readPlayerJsUrl();
            var sts = readSts();
            var sig = (adaptiveRaw.length > 0 ? 'A' : 'P') + ':' + (playerJsUrl ? 'J' : '0') + ':' + (vd ? 'V' : '0');
            if (window.__ofaSentYtVids[prVid] === sig) return true;
            // Allow upgrading from a partial initial payload to a richer one with playerJsUrl/adaptiveFormats.
            var prev = window.__ofaSentYtVids[prVid];
            if (prev && prev.indexOf('A:J:') === 0 && sig.indexOf('A:J:') !== 0) return true;
            var payloadObj = {
              videoDetails: pr.videoDetails || { videoId: prVid },
              streamingData: {
                expiresInSeconds: pr.streamingData.expiresInSeconds,
                formats: projectFormatArray(progRaw),
                adaptiveFormats: projectFormatArray(adaptiveRaw)
              }
            };
            if (vd) {
              payloadObj.responseContext = { visitorData: vd };
            }
            if (playerJsUrl) {
              payloadObj.playerJsUrl = playerJsUrl;
            }
            if (sts !== '' && sts !== null && sts !== undefined) {
              payloadObj.sts = sts;
            }
            var sid = pr.serviceIntegrityDimensions || (rawObj && rawObj.serviceIntegrityDimensions);
            if (!window.__ofaSabrPotByVid[prVid] && sid && typeof sid.poToken === 'string' && sid.poToken.length >= 16) {
              payloadObj.serviceIntegrityDimensions = { poToken: sid.poToken };
              emitSessionTokens(prVid, vd, sid.poToken);
            } else if (vd) {
              emitSessionTokens(prVid, vd, '');
            }
            var compact = JSON.stringify(payloadObj);
            window.__ofaSentYtVids[prVid] = sig;
            window.OneForAllYtHook.onPlayerResponse(prVid, href, compact);
            // base.js can load after the first response: look again so Rust still gets its URL.
            if (!playerJsUrl && !window.__ofaPlayerJsRetryByVid[prVid]) {
              window.__ofaPlayerJsRetryByVid[prVid] = true;
              setTimeout(inspectGlobals, 500);
              setTimeout(inspectGlobals, 1500);
              setTimeout(inspectGlobals, 3500);
            }
            return true;
          } catch (_e) { return false; }
        }
        function emitFromText(txt){
          try {
            if (!extractWatchVid(location && location.href ? location.href : '')) return;
            if (!txt || typeof txt !== 'string' || txt.indexOf('streamingData') === -1) return;
            var parsed = JSON.parse(txt);
            emitPlayerObj(parsed);
          } catch (_e) {}
        }
        function inspectYtCfgForPot(){
          try {
            if (!window.ytcfg || typeof window.ytcfg.get !== 'function') return;
            var vd = readYtCfg('VISITOR_DATA');
            var directPot = readYtCfg('PO_TOKEN');
            if (typeof directPot === 'string' && directPot.length >= 16) {
              emitSessionTokens('', typeof vd === 'string' ? vd : '', directPot);
            } else if (typeof vd === 'string' && vd) {
              emitSessionTokens('', vd, '');
            }
            var cfgMap = readYtCfg('WEB_PLAYER_CONTEXT_CONFIGS');
            if (cfgMap && typeof cfgMap === 'object') {
              var keys = Object.keys(cfgMap);
              for (var i = 0; i < keys.length; i++) {
                var entry = cfgMap[keys[i]];
                if (!entry || typeof entry !== 'object') continue;
                if (typeof entry.poToken === 'string' && entry.poToken.length >= 16) {
                  emitSessionTokens('', typeof vd === 'string' ? vd : '', entry.poToken);
                }
                if (typeof entry.serializedExperimentFlags === 'string' && entry.serializedExperimentFlags.indexOf('poToken') !== -1) {
                  var m = /"poToken"\s*:\s*"([^"]+)"/.exec(entry.serializedExperimentFlags);
                  if (m && m[1] && m[1].length >= 16) {
                    emitSessionTokens('', typeof vd === 'string' ? vd : '', m[1]);
                  }
                }
                if (entry.serviceIntegrityDimensions && typeof entry.serviceIntegrityDimensions.poToken === 'string' && entry.serviceIntegrityDimensions.poToken.length >= 16) {
                  emitSessionTokens('', typeof vd === 'string' ? vd : '', entry.serviceIntegrityDimensions.poToken);
                }
              }
            }
          } catch (_yc) {}
        }
        function inspectGlobals(){
          try {
            if (!extractWatchVid(location && location.href ? location.href : '')) return false;
            inspectYtCfgForPot();
            var mp = document.querySelector('#movie_player');
            if (mp && typeof mp.getPlayerResponse === 'function') {
              try {
                var mpr = mp.getPlayerResponse();
                scanPlayerObjForPot(mpr);
                if (emitPlayerObj(mpr)) return true;
              } catch (_mp) {}
            }
            if (window.ytInitialPlayerResponse) {
              scanPlayerObjForPot(window.ytInitialPlayerResponse);
              if (emitPlayerObj(window.ytInitialPlayerResponse)) return true;
            }
            if (window.ytplayer && window.ytplayer.config && window.ytplayer.config.args) {
              var raw = window.ytplayer.config.args.raw_player_response || window.ytplayer.config.args.player_response;
              if (typeof raw === 'string') {
                try {
                  var parsedRaw = JSON.parse(raw);
                  scanPlayerObjForPot(parsedRaw);
                  if (emitPlayerObj(parsedRaw)) return true;
                } catch (_p) {}
              } else if (raw && typeof raw === 'object') {
                scanPlayerObjForPot(raw);
                if (emitPlayerObj(raw)) return true;
              }
            }
          } catch (_e) {}
          return false;
        }
        function clearPerfPotTimers(){
          try {
            var timers = window.__ofaPerfPotTimers || [];
            for (var i = 0; i < timers.length; i++) {
              clearTimeout(timers[i]);
            }
            window.__ofaPerfPotTimers = [];
          } catch (_ct) {}
        }
        function scanPerformanceResourcesForPot(){
          try {
            var pageVid = extractWatchVid(location && location.href ? location.href : '');
            if (!pageVid || window.__ofaPotCapturedByVid[pageVid]) return true;
            if (!window.performance || typeof window.performance.getEntriesByType !== 'function') return false;
            var entries = window.performance.getEntriesByType('resource');
            if (!entries || !entries.length) return false;
            for (var i = entries.length - 1; i >= 0; i--) {
              var name = entries[i] && entries[i].name;
              if (
                typeof name === 'string' &&
                name.indexOf('googlevideo.com/videoplayback') !== -1 &&
                name.indexOf('pot=') !== -1
              ) {
                emitLiveStream(name);
                if (window.__ofaPotCapturedByVid[pageVid]) return true;
              }
            }
          } catch (_pr) {}
          return false;
        }
        function schedulePerfPotScan(){
          clearPerfPotTimers();
          var pageVid = extractWatchVid(location && location.href ? location.href : '');
          if (!pageVid || window.__ofaPotCapturedByVid[pageVid]) return;
          if (scanPerformanceResourcesForPot()) return;
          var delays = [800, 1800, 3000, 4500];
          for (var i = 0; i < delays.length; i++) {
            window.__ofaPerfPotTimers.push(setTimeout(function(){
              scanPerformanceResourcesForPot();
            }, delays[i]));
          }
        }
        function scheduleYtInspect(){
          if (!extractWatchVid(location && location.href ? location.href : '')) {
            clearPerfPotTimers();
            return;
          }
          schedulePerfPotScan();
          if (inspectGlobals()) return;
          setTimeout(inspectGlobals, 120);
          setTimeout(inspectGlobals, 350);
          setTimeout(inspectGlobals, 800);
        }
        window.__ofaScheduleYtInspect = scheduleYtInspect;
        function extractFetchUrl(input){
          try {
            if (typeof input === 'string') return input;
            if (typeof URL !== 'undefined' && input instanceof URL) return input.href;
            if (input && typeof input.url === 'string') return input.url;
          } catch (_eu) {}
          return '';
        }
        function extractFetchMethod(input, init){
          try {
            if (init && typeof init.method === 'string' && init.method) {
              return init.method.toUpperCase();
            }
            if (input && typeof input.method === 'string' && input.method) {
              return input.method.toUpperCase();
            }
          } catch (_em) {}
          return 'GET';
        }
        function decodeBodyText(body){
          try {
            if (!body) return '';
            if (typeof body === 'string') return body;
            if (typeof TextDecoder === 'function' && typeof ArrayBuffer !== 'undefined') {
              if (body instanceof ArrayBuffer) {
                return new TextDecoder('utf-8').decode(body);
              }
              if (ArrayBuffer.isView && ArrayBuffer.isView(body)) {
                return new TextDecoder('utf-8').decode(new Uint8Array(body.buffer, body.byteOffset, body.byteLength));
              }
            }
          } catch (_db) {}
          return '';
        }
        function bodyBytesView(body){
          try {
            if (!body) return null;
            if (typeof ArrayBuffer !== 'undefined') {
              if (body instanceof ArrayBuffer) return new Uint8Array(body);
              if (ArrayBuffer.isView && ArrayBuffer.isView(body)) {
                return new Uint8Array(body.buffer, body.byteOffset, body.byteLength);
              }
            }
            if (typeof body === 'string' && body.length > 0 && typeof TextEncoder === 'function') {
              return new TextEncoder().encode(body);
            }
          } catch (_bv) {}
          return null;
        }
        function readProtoVarint(bytes, pos, end){
          var value = 0;
          var scale = 1;
          for (var i = 0; i < 10 && pos < end; i++) {
            var b = bytes[pos++];
            value += (b & 127) * scale;
            if (b < 128) return { value: value, next: pos };
            scale *= 128;
          }
          return null;
        }
        // Returns [start, end) of the last length-delimited `wanted` field, or null if the
        // field is absent or the message is malformed.
        function findProtoBytesField(bytes, start, end, wanted){
          var pos = start;
          var found = null;
          while (pos < end) {
            var tag = readProtoVarint(bytes, pos, end);
            if (!tag) return null;
            pos = tag.next;
            var field = Math.floor(tag.value / 8);
            var wire = tag.value % 8;
            if (field === 0) return null;
            if (wire === 0) {
              var skipped = readProtoVarint(bytes, pos, end);
              if (!skipped) return null;
              pos = skipped.next;
            } else if (wire === 1) {
              pos += 8;
            } else if (wire === 5) {
              pos += 4;
            } else if (wire === 2) {
              var len = readProtoVarint(bytes, pos, end);
              if (!len || len.value > end - len.next) return null;
              if (field === wanted) found = [len.next, len.next + len.value];
              pos = len.next + len.value;
            } else {
              return null;
            }
            if (pos > end) return null;
          }
          return found;
        }
        // VideoPlaybackAbrRequest.streamer_context (19) -> StreamerContext.po_token (2).
        function extractSabrPoToken(bytes){
          try {
            if (!bytes || !bytes.length || bytes.length > 1048576) return '';
            var context = findProtoBytesField(bytes, 0, bytes.length, 19);
            if (!context) return '';
            var token = findProtoBytesField(bytes, context[0], context[1], 2);
            if (!token) return '';
            var size = token[1] - token[0];
            if (size < 32 || size > 512) return '';
            var binary = '';
            for (var i = token[0]; i < token[1]; i++) binary += String.fromCharCode(bytes[i]);
            var pot = btoa(binary).replace(/\+/g, '-').replace(/\//g, '_');
            return (pot.length >= 44 && pot.length <= 512) ? pot : '';
          } catch (_sx) {}
          return '';
        }
        function emitSabrPoToken(bytes, vid){
          try {
            var pot = extractSabrPoToken(bytes);
            var hook = window.OneForAllYtHook;
            if (!pot || !hook || typeof hook.onSabrPoToken !== 'function') return;
            if (vid) {
              window.__ofaSabrPotByVid[vid] = pot;
              window.__ofaPotCapturedByVid[vid] = true;
            }
            var key = 'sabr|' + vid + '|' + pot;
            if (window.__ofaSentPoTokens[key]) return;
            window.__ofaSentPoTokens[key] = true;
            hook.onSabrPoToken(vid, readVisitorData(null), pot);
          } catch (_se) {}
        }
        // Only reads the body: the caller's buffer, Blob or Request is never modified or consumed.
        function captureSabrBody(url, method, body){
          try {
            if (!body || method !== 'POST' || url.indexOf('googlevideo.com/videoplayback') === -1) return;
            var vid = extractWatchVid(location && location.href ? location.href : '');
            if (typeof Blob !== 'undefined' && body instanceof Blob) {
              if (body.size > 1048576) return;
              body.arrayBuffer().then(function(buf){
                emitSabrPoToken(new Uint8Array(buf), vid);
              }).catch(function(){});
            } else if (typeof body !== 'string') {
              emitSabrPoToken(bodyBytesView(body), vid);
            }
          } catch (_cb) {}
        }
        function summarizeProtoPoCandidates(bytes){
          try {
            if (!bytes || !bytes.length) return '';
            var maxScan = bytes.length < 8192 ? bytes.length : 8192;
            var count = 0;
            var bestLen = 0;
            var bestPfx = '';
            var runStart = -1;
            for (var i = 0; i <= maxScan; i++) {
              var b = i < maxScan ? bytes[i] : 0;
              var isB64Url =
                (b >= 65 && b <= 90) ||
                (b >= 97 && b <= 122) ||
                (b >= 48 && b <= 57) ||
                b === 45 || b === 95;
              if (isB64Url) {
                if (runStart < 0) runStart = i;
              } else {
                if (runStart >= 0) {
                  var rLen = i - runStart;
                  if (rLen >= 48 && rLen <= 256) {
                    count++;
                    if (rLen > bestLen) {
                      bestLen = rLen;
                      bestPfx = String.fromCharCode(
                        bytes[runStart], bytes[runStart + 1], bytes[runStart + 2], bytes[runStart + 3]
                      );
                    }
                  }
                  runStart = -1;
                }
              }
            }
            if (count === 0) return 'b64=0';
            return 'b64=' + count + ',maxLen=' + bestLen + ',pfx=' + bestPfx;
          } catch (_spb) {}
          return '';
        }
        function reportVideoPlaybackDiagnostic(rawUrl, src, method, bodyObj){
          try {
            var hook = window.OneForAllYtHook;
            if (!hook || typeof hook.onVideoPlaybackDiagnostic !== 'function') return;
            var pageVid = extractWatchVid(location && location.href ? location.href : '');
            var keyVid = pageVid || 'unknown';
            var bytes = bodyBytesView(bodyObj);
            var bodyLen = bytes ? bytes.length : -1;
            var nextLevel = bodyLen >= 0 ? 2 : 1;
            var prevLevel = window.__ofaVideoPlaybackDiagSent[keyVid] || 0;
            if (prevLevel >= nextLevel) return;
            window.__ofaVideoPlaybackDiagSent[keyVid] = nextLevel;
            var parsed = new URL(rawUrl, location.href);
            var idParam = parsed.searchParams.get('id') || '';
            var eiParam = parsed.searchParams.get('ei') || '';
            var note = bodyLen >= 0 ? summarizeProtoPoCandidates(bytes) : 'url_only';
            hook.onVideoPlaybackDiagnostic(
              pageVid,
              src || 'js_gvs',
              method || 'GET',
              false,
              bodyLen,
              idParam,
              eiParam,
              note
            );
          } catch (_vd) {}
        }
        function emitPoToken(pot, streamUrl, optVid, optVd){
          try {
            emitSessionTokens(optVid, optVd, pot);
            if (streamUrl && streamUrl.indexOf('googlevideo.com/videoplayback') !== -1) {
              emitLiveStream(streamUrl, 'js_pot', 'GET', null);
            }
          } catch (_pt) {}
        }
        function emitLiveStream(u, src, method, bodyObj){
          try {
            if (!u || typeof u !== 'string') return;
            if (u.indexOf('googlevideo.com/videoplayback') === -1) return;
            var parsed = new URL(u, location.href);
            var pot = parsed.searchParams.get('pot') || '';
            var itag = parsed.searchParams.get('itag') || '';
            var isUmp = u.indexOf('ump=1') !== -1;
            var pageVid = extractWatchVid(location && location.href ? location.href : '');
            if (pot && pot.length >= 16) {
              emitSessionTokens(pageVid, readVisitorData(null), pot);
            } else {
              reportVideoPlaybackDiagnostic(u, src || 'js_gvs', method || 'GET', bodyObj);
            }
            if (!pageVid) return;
            if (!pot && (!itag || isUmp)) return;
            var sKey = pageVid + '|' + itag + '|' + (pot ? pot.slice(0, 12) : '');
            if (window.__ofaSentLiveStreams[sKey]) return;
            window.__ofaSentLiveStreams[sKey] = true;
            if (window.OneForAllYtHook && typeof window.OneForAllYtHook.onYoutubeLiveStream === 'function') {
              window.OneForAllYtHook.onYoutubeLiveStream(pageVid, parsed.toString());
            } else if (pot && window.OneForAllYtHook && typeof window.OneForAllYtHook.onPoTokenDetected === 'function') {
              window.OneForAllYtHook.onPoTokenDetected(pageVid, pot, parsed.toString());
            }
          } catch (_ls) {}
        }
        function scanUrlForPot(u){
          emitLiveStream(u, 'js_url', 'GET', null);
        }
        function scanPlayerObjForPot(obj){
          try {
            if (!obj || typeof obj !== 'object') return;
            var optVid =
              (typeof obj.videoId === 'string' && obj.videoId) ||
              (obj.videoDetails && typeof obj.videoDetails.videoId === 'string' && obj.videoDetails.videoId) ||
              (obj.playerResponse && obj.playerResponse.videoDetails && typeof obj.playerResponse.videoDetails.videoId === 'string' && obj.playerResponse.videoDetails.videoId) ||
              '';
            var vd = readVisitorData(obj);
            var sid =
              obj.serviceIntegrityDimensions ||
              (obj.playerResponse && obj.playerResponse.serviceIntegrityDimensions) ||
              (obj.playerRequest && obj.playerRequest.serviceIntegrityDimensions);
            var pot =
              (sid && typeof sid.poToken === 'string' && sid.poToken) ||
              (typeof obj.poToken === 'string' && obj.poToken) ||
              '';
            // A player-request token must not replace the streaming (SABR) token for this video.
            var potVid = optVid || extractWatchVid(location && location.href ? location.href : '');
            if (window.__ofaSabrPotByVid[potVid]) pot = '';
            if ((pot && pot.length >= 16) || (vd && optVid)) {
              emitSessionTokens(optVid, vd, pot);
            }
            var sd = obj.streamingData || (obj.playerResponse && obj.playerResponse.streamingData);
            if (sd) {
              var arr = (sd.adaptiveFormats || []).concat(sd.formats || []);
              for (var i = 0; i < arr.length; i++) {
                if (arr[i] && typeof arr[i].url === 'string' && arr[i].url.indexOf('pot=') !== -1) {
                  scanUrlForPot(arr[i].url);
                  break;
                }
              }
            }
          } catch (_sp) {}
        }
        function scanJsonBodyForPot(txt){
          try {
            if (!txt || typeof txt !== 'string') return;
            if (
              txt.indexOf('poToken') !== -1 ||
              txt.indexOf('serviceIntegrityDimensions') !== -1 ||
              txt.indexOf('visitorData') !== -1
            ) {
              scanPlayerObjForPot(JSON.parse(txt));
            }
          } catch (_sb) {}
        }
        if (!window.__ofaYtHookInstalled) {
          window.__ofaYtHookInstalled = true;
          window.__ofaYtHooked = true;
          try {
            var origFetch = window.fetch;
            if (typeof origFetch === 'function') {
              window.fetch = function(input, init){
                var reqUrl = '';
                var reqMethod = 'GET';
                try {
                  reqUrl = extractFetchUrl(input);
                  reqMethod = extractFetchMethod(input, init);
                  if (reqUrl) {
                    if (reqUrl.indexOf('googlevideo.com/videoplayback') !== -1) {
                      var gvsBody = (init && init.body) ? init.body : null;
                      captureSabrBody(reqUrl, reqMethod, gvsBody);
                      emitLiveStream(reqUrl, 'fetch_gvs', reqMethod, gvsBody);
                      if (
                        !gvsBody &&
                        reqMethod === 'POST' &&
                        typeof Request !== 'undefined' &&
                        input instanceof Request &&
                        typeof input.clone === 'function'
                      ) {
                        var sabrVid = extractWatchVid(location && location.href ? location.href : '');
                        input.clone().arrayBuffer().then(function(buf){
                          emitSabrPoToken(new Uint8Array(buf), sabrVid);
                          reportVideoPlaybackDiagnostic(reqUrl, 'fetch_gvs', reqMethod, buf);
                        }).catch(function(){});
                      }
                    }
                    if (reqUrl.indexOf('/youtubei/v1/player') !== -1) {
                      if (init && init.body) {
                        scanJsonBodyForPot(decodeBodyText(init.body));
                      } else if (typeof Request !== 'undefined' && input instanceof Request && typeof input.clone === 'function') {
                        input.clone().text().then(function(reqTxt){
                          scanJsonBodyForPot(reqTxt);
                        }).catch(function(){});
                      }
                    }
                  }
                } catch (_fr) {}
                var promise = origFetch.apply(this, arguments);
                try {
                  if (
                    reqUrl &&
                    reqUrl.indexOf('/youtubei/v1/player') !== -1 &&
                    promise && typeof promise.then === 'function'
                  ) {
                    promise.then(function(resp){
                      try {
                        if (resp && resp.ok && typeof resp.clone === 'function') {
                          resp.clone().text().then(function(txt){
                            emitFromText(txt);
                            scanJsonBodyForPot(txt);
                          }).catch(function(){});
                        }
                      } catch (_c) {}
                    }).catch(function(){});
                  }
                } catch (_fp) {}
                return promise;
              };
            }
          } catch (_f) {}
          try {
            var origOpen = XMLHttpRequest.prototype.open;
            var origSend = XMLHttpRequest.prototype.send;
            if (typeof origOpen === 'function' && typeof origSend === 'function') {
              XMLHttpRequest.prototype.open = function(method, url){
                try {
                  var sUrl = extractFetchUrl(url);
                  this.__ofaYtUrl = sUrl;
                  this.__ofaYtMethod = method ? String(method).toUpperCase() : 'GET';
                  if (sUrl && sUrl.indexOf('googlevideo.com/videoplayback') !== -1) {
                    emitLiveStream(sUrl, 'xhr_gvs', this.__ofaYtMethod, null);
                  }
                } catch (_o) {}
                return origOpen.apply(this, arguments);
              };
              XMLHttpRequest.prototype.send = function(body){
                try {
                  var u = this.__ofaYtUrl || '';
                  var m = this.__ofaYtMethod || 'GET';
                  if (u) {
                    if (u.indexOf('googlevideo.com/videoplayback') !== -1) {
                      captureSabrBody(u, m, body);
                      emitLiveStream(u, 'xhr_gvs', m, body);
                    }
                    if (u.indexOf('/youtubei/v1/player') !== -1) {
                      if (body) {
                        scanJsonBodyForPot(decodeBodyText(body));
                      }
                      if (!this.__ofaYtXhrBound) {
                        this.__ofaYtXhrBound = true;
                        this.addEventListener('load', function(){
                          try {
                            if (this.status >= 200 && this.status < 300) {
                              if ((!this.responseType || this.responseType === 'text') && typeof this.responseText === 'string') {
                                emitFromText(this.responseText);
                                scanJsonBodyForPot(this.responseText);
                              } else if (this.responseType === 'json' && this.response && typeof this.response === 'object') {
                                emitPlayerObj(this.response);
                                scanPlayerObjForPot(this.response);
                              }
                            }
                          } catch (_xl) {}
                        }, false);
                      }
                    }
                  }
                } catch (_xs) {}
                return origSend.apply(this, arguments);
              };
            }
          } catch (_x) {}
          try {
            if (typeof Response !== 'undefined' && Response.prototype && typeof Response.prototype.json === 'function') {
              var origRespJson = Response.prototype.json;
              Response.prototype.json = function(){
                var p = origRespJson.apply(this, arguments);
                try {
                  var respUrl = (this && typeof this.url === 'string') ? this.url : '';
                  var isPlayerLike = respUrl.indexOf('/youtubei/v1/player') !== -1 || respUrl === '';
                  if (isPlayerLike && p && typeof p.then === 'function') {
                    p.then(function(data){
                      try {
                        if (!data || typeof data !== 'object') return;
                        if (data.streamingData || (data.playerResponse && data.playerResponse.streamingData)) {
                          emitPlayerObj(data);
                        }
                        if (
                          data.poToken ||
                          data.serviceIntegrityDimensions ||
                          data.responseContext ||
                          (data.playerResponse && (data.playerResponse.poToken || data.playerResponse.serviceIntegrityDimensions))
                        ) {
                          scanPlayerObjForPot(data);
                        }
                      } catch (_rjData) {}
                    }).catch(function(){});
                  }
                } catch (_rj) {}
                return p;
              };
            }
          } catch (_rjWrap) {}
          try {
            if (typeof PerformanceObserver === 'function') {
              var potObserver = new PerformanceObserver(function(list){
                try {
                  var entries = list && typeof list.getEntries === 'function' ? list.getEntries() : [];
                  for (var i = 0; i < entries.length; i++) {
                    var name = entries[i] && entries[i].name;
                    if (
                      typeof name === 'string' &&
                      name.indexOf('googlevideo.com/videoplayback') !== -1 &&
                      name.indexOf('pot=') !== -1
                    ) {
                      emitLiveStream(name);
                    }
                  }
                } catch (_poCb) {}
              });
              potObserver.observe({ type: 'resource', buffered: true });
            }
          } catch (_poErr) {}
          window.addEventListener('yt-navigate-finish', scheduleYtInspect, true);
          document.addEventListener('yt-navigate-finish', scheduleYtInspect, true);
          window.addEventListener('popstate', scheduleYtInspect, true);
        }
        scheduleYtInspect();
      })();
      """

    @Volatile var latestYoutubePoToken: String = ""

    private val cachedVisitorData = AtomicReference("")
    private val cachedYoutubeCookies = AtomicReference("")

    /**
     * Latest `(poToken, visitorData, cookies)` seen by the browser. Safe on any thread: it only
     * reads cached values and never calls into `WebView` or `CookieManager`.
     */
    fun getYoutubeSessionSnapshot(): Triple<String, String, String> =
      Triple(latestYoutubePoToken, cachedVisitorData.get(), cachedYoutubeCookies.get())

    private const val MIN_PO_TOKEN_LENGTH = 16
    private const val MIN_SABR_PO_TOKEN_CHARS = 44
    private const val MAX_SABR_PO_TOKEN_CHARS = 512
    private const val GLOBAL_VISITOR_KEY = "__global__"
    private const val DEFAULT_ALLOWED_CORS_HEADERS =
      "x-goog-visitor-id, content-type, authorization, x-youtube-client-name, x-youtube-client-version, x-goog-authuser"
    private val EMPTY_BYTES = ByteArray(0)
    private val DEFAULT_BLOCKED_CORS_HEADERS =
      mapOf(
        "Access-Control-Allow-Origin" to "*",
        "Access-Control-Allow-Methods" to "GET, POST, OPTIONS, HEAD",
        "Access-Control-Allow-Headers" to DEFAULT_ALLOWED_CORS_HEADERS,
        "Access-Control-Max-Age" to "86400",
        "Vary" to "Origin, Access-Control-Request-Headers",
        "Cache-Control" to "no-store",
      )

    private val BUILTIN_UA_MAP =
      mapOf(
        "chrome_android" to
          "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36",
        "chrome_desktop" to
          "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Safari/537.36",
        "tor_browser" to
          "Mozilla/5.0 (Windows NT 10.0; rv:128.0) Gecko/20100101 Firefox/128.0",
        "firefox_android" to
          "Mozilla/5.0 (Android 17; Mobile; rv:162.0) Gecko/162.0 Firefox/162.0",
        "firefox_desktop" to
          "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:162.0) Gecko/20100101 Firefox/162.0",
        "brave" to
          "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36",
        "edge" to
          "Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/159.0.0.0 Mobile Safari/537.36 EdgA/159.0.0.0",
        "safari" to
          "Mozilla/5.0 (iPhone; CPU iPhone OS 18_7 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/27.3 Mobile/15E148 Safari/604.1",
      )

    private val VERSION_MARKER_REGEX = Regex("""Version/\d+(\.\d+)*\s*""")
    private val TRAILING_MAJOR_DIGITS = Regex("""(\d+)""")

    private fun parseTrailingMajor(value: String, prefix: String): Int? {
      if (!value.startsWith(prefix)) return null
      return TRAILING_MAJOR_DIGITS.find(value.removePrefix(prefix).trim())?.value?.toIntOrNull()
    }

    private fun parseTokenMajor(value: String, token: String): Int? {
      val idx = value.indexOf(token)
      if (idx < 0) return null
      return TRAILING_MAJOR_DIGITS.find(value.substring(idx + token.length))?.value?.toIntOrNull()
    }

    /**
     * Thin preset-key normalizer matching Rust `models.rs::migrate_legacy_ua_selection` so stale
     * saved built-in keys/labels upgrade seamlessly to December 2026 presets without ever touching
     * user-entered Custom User-Agents.
     */
    fun normalizeLegacyUaSelection(
      rawKey: String,
      customUserAgents: List<com.oneforall.oneforall.nativebridge.CustomUserAgentDto>,
    ): String {
      val trimmed = rawKey.trim()
      if (trimmed.isEmpty()) return "chrome_android"
      if (BUILTIN_UA_MAP.containsKey(trimmed)) return trimmed
      if (customUserAgents.any { it.id == trimmed || it.name.equals(trimmed, true) }) {
        return trimmed
      }
      val lower = trimmed.lowercase(Locale.US)
      return when {
        lower == "chrome android" ||
          (parseTrailingMajor(lower, "chrome_android_") ?: Int.MAX_VALUE) < 159 ||
          (parseTrailingMajor(lower, "chrome android ") ?: Int.MAX_VALUE) < 159 ||
          (parseTrailingMajor(lower, "chrome_") ?: Int.MAX_VALUE) < 159 -> "chrome_android"
        lower == "chrome desktop" ||
          (parseTrailingMajor(lower, "chrome_desktop_") ?: Int.MAX_VALUE) < 159 ||
          (parseTrailingMajor(lower, "chrome desktop ") ?: Int.MAX_VALUE) < 159 -> "chrome_desktop"
        lower == "firefox android" ||
          (parseTrailingMajor(lower, "firefox_android_") ?: Int.MAX_VALUE) < 162 ||
          (parseTrailingMajor(lower, "firefox android ") ?: Int.MAX_VALUE) < 162 -> "firefox_android"
        lower == "firefox desktop" ||
          (parseTrailingMajor(lower, "firefox_desktop_") ?: Int.MAX_VALUE) < 162 ||
          (parseTrailingMajor(lower, "firefox desktop ") ?: Int.MAX_VALUE) < 162 -> "firefox_desktop"
        lower == "microsoft edge" ||
          lower == "edge android" ||
          (parseTrailingMajor(lower, "edge_android_") ?: Int.MAX_VALUE) < 159 ||
          (parseTrailingMajor(lower, "edge android ") ?: Int.MAX_VALUE) < 159 -> "edge"
        lower == "brave" ||
          lower == "brave android" ||
          (parseTrailingMajor(lower, "brave_android_") ?: Int.MAX_VALUE) < 159 ||
          (parseTrailingMajor(lower, "brave android ") ?: Int.MAX_VALUE) < 159 -> "brave"
        lower == "safari" ||
          lower == "safari ios" ||
          (parseTrailingMajor(lower, "safari_ios_") ?: Int.MAX_VALUE) < 27 -> "safari"
        trimmed.contains("Android 15; Pixel 9") &&
          trimmed.contains("Mobile Safari/537.36") &&
          !trimmed.contains("Edg") &&
          (parseTokenMajor(trimmed, "Chrome/") ?: Int.MAX_VALUE) < 159 -> "chrome_android"
        trimmed.contains("Windows NT 10.0; Win64; x64") &&
          trimmed.contains("Safari/537.36") &&
          (parseTokenMajor(trimmed, "Chrome/") ?: Int.MAX_VALUE) < 159 ->
          if (trimmed.contains("Edg/")) "edge" else "chrome_desktop"
        trimmed.contains("Android 15; Mobile; rv:") &&
          (parseTokenMajor(trimmed, "Firefox/") ?: Int.MAX_VALUE) < 162 -> "firefox_android"
        trimmed.contains("X11; Linux x86_64; rv:") &&
          (parseTokenMajor(trimmed, "Firefox/") ?: Int.MAX_VALUE) < 162 -> "firefox_desktop"
        trimmed.contains("Macintosh; Intel Mac OS X 14_7_4") &&
          trimmed.contains("Version/18.3 Safari/605.1.15") -> "safari"
        else -> trimmed
      }
    }

    fun resolveCleanChromeUserAgent(url: String, settings: AppSettingsDto): String {
      val isHttps = !url.lowercase(Locale.US).startsWith("http://")
      val rawKey = if (isHttps) settings.activeHttpsUa else settings.activeHttpUa
      val key = normalizeLegacyUaSelection(rawKey, settings.customUserAgents)
      val rawUa =
        BUILTIN_UA_MAP[key]
          ?: settings.customUserAgents.firstOrNull { it.id == key || it.name.equals(key, true) }?.value
          ?: key.takeIf { it.contains('/') }
          ?: BUILTIN_UA_MAP.getValue("chrome_android")

      val withoutWv = rawUa.replace("; wv)", ")").replace(";wv)", ")")
      // Only strip Android WebView's Version/4.0 marker on Chromium/WebView strings so Safari keeps Version/27.3.
      val withoutWvVersion =
        if (withoutWv.contains("Chrome/") || rawUa.contains("; wv)") || rawUa.contains(";wv)")) {
          withoutWv.replace(VERSION_MARKER_REGEX, "")
        } else {
          withoutWv
        }
      return withoutWvVersion.replace(Regex("""\s{2,}"""), " ").trim()
    }

    fun normalizeUrlOrSearch(rawInput: String): String {
      val trimmed = rawInput.trim()
      if (trimmed.isEmpty()) return ""
      val lower = trimmed.lowercase(Locale.US)
      if (
        lower.startsWith("http://") ||
          lower.startsWith("https://") ||
          lower.startsWith("about:") ||
          lower.startsWith("file:") ||
          lower.startsWith("data:") ||
          lower.startsWith("magnet:?") ||
          lower.startsWith("ed2k://")
      ) {
        return trimmed
      }
      val isLocalhost =
        lower == "localhost" ||
          lower.startsWith("localhost:") ||
          lower.startsWith("localhost/")
      val isSearchQuery = trimmed.contains(' ') || (!trimmed.contains('.') && !isLocalhost)
      if (isSearchQuery) {
        val encoded = runCatching { URLEncoder.encode(trimmed, "UTF-8") }.getOrElse { Uri.encode(trimmed) }
        return "https://duckduckgo.com/?q=$encoded"
      }
      val hostPart = lower.substringBefore('/').substringBefore('?').substringBefore('#')
      return if (hostPart.endsWith(".onion")) {
        "http://$trimmed"
      } else {
        "https://$trimmed"
      }
    }

    fun extractHostDomain(url: String): String =
      runCatching {
        Uri.parse(url).host?.lowercase(Locale.US)?.removePrefix("www.").orEmpty()
      }.getOrDefault("")

    fun extractOrigin(url: String?): String? {
      val raw = url?.trim()?.takeIf { it.isNotEmpty() } ?: return null
      return runCatching {
        val uri = Uri.parse(raw)
        val scheme = uri.scheme?.takeIf { it.isNotBlank() } ?: return null
        val host = uri.host?.takeIf { it.isNotBlank() } ?: return null
        val portPart = if (uri.port > 0) ":${uri.port}" else ""
        "$scheme://$host$portPart"
      }.getOrNull()
    }

    private fun findHeaderIgnoreCase(headers: Map<String, String>, name: String): String? =
      headers.entries
        .firstOrNull { it.key.equals(name, ignoreCase = true) }
        ?.value
        ?.trim()
        ?.takeIf { it.isNotEmpty() }

    /**
     * Strips partial-buffer and conditional headers (`Range`, `If-Range`, `If-Modified-Since`,
     * `If-None-Match`, `Content-Range`) case-insensitively and retains only safe auth/context
     * headers (`Cookie`, `Referer`, `Origin`, `User-Agent`, `Accept`).
     */
    fun sanitizeMediaRequestHeaders(raw: Map<String, String>): Map<String, String> {
      if (raw.isEmpty()) return emptyMap()
      val clean = LinkedHashMap<String, String>(raw.size.coerceAtMost(SAFE_MEDIA_HEADERS.size))
      for ((rawKey, rawVal) in raw) {
        val trimmedKey = rawKey.trim()
        val trimmedVal = rawVal.trim()
        if (trimmedKey.isEmpty() || trimmedVal.isEmpty()) continue
        val lowerKey = trimmedKey.lowercase(Locale.US)
        if (lowerKey in POISONED_MEDIA_HEADERS) continue
        val canonicalKey = SAFE_MEDIA_HEADERS[lowerKey] ?: continue
        clean[canonicalKey] = trimmedVal
      }
      return clean
    }

    /**
     * Extracts the full entity length after `/` from a `Content-Range` header (e.g.
     * `bytes 0-10485759/52428800` -> `52428800`). Returns `0L` for unknown (`*`) or invalid values.
     */
    fun parseContentRangeTotalBytes(raw: String?): Long {
      val trimmed = raw?.trim()?.takeIf { it.isNotEmpty() } ?: return 0L
      val match = CONTENT_RANGE_TOTAL_REGEX.find(trimmed) ?: return 0L
      return match.groupValues.getOrNull(1)?.toLongOrNull()?.takeIf { it > 0L } ?: 0L
    }

    /**
     * Normalizes media URLs matching Rust `network.rs::canonicalize_media_url`: removes `#...`
     * fragments and (for non-YouTube GVS URLs) transient seek/range/cache-bust query params so
     * multi-range playback requests coalesce onto a single entry per tab.
     */
    fun canonicalizeMediaUrl(raw: String): String {
      val trimmed = raw.trim()
      if (trimmed.isEmpty()) return ""
      val withoutFragment = trimmed.substringBefore('#')
      val parsed = runCatching { URI(withoutFragment) }.getOrNull()
      val hostLower = parsed?.host?.lowercase(Locale.US).orEmpty()
      val isGvs =
        hostLower == "googlevideo.com" || hostLower.endsWith(".googlevideo.com")
      val qIdx = withoutFragment.indexOf('?')
      if (qIdx < 0 || isGvs) {
        return withoutFragment
      }
      val base = withoutFragment.substring(0, qIdx)
      val rawQuery = withoutFragment.substring(qIdx + 1)
      if (rawQuery.isEmpty()) return base
      val kept =
        rawQuery.split('&').filter { pair ->
          if (pair.isEmpty()) return@filter false
          val key = pair.substringBefore('=').lowercase(Locale.US)
          key !in TRANSIENT_MEDIA_QUERY_PARAMS
        }
      return if (kept.isEmpty()) base else "$base?${kept.joinToString("&")}"
    }

    /**
     * Pure-JVM `.onion` host detector usable in both Android runtime and unit tests.
     */
    fun isOnionUrlHost(url: String): Boolean {
      val trimmed = url.trim()
      if (trimmed.isEmpty()) return false
      val uriHost =
        runCatching { URI(trimmed.substringBefore('#')).host?.lowercase(Locale.US) }.getOrNull()
      if (!uriHost.isNullOrEmpty()) {
        return uriHost.endsWith(".onion")
      }
      val afterScheme =
        if (trimmed.contains("://")) trimmed.substringAfter("://") else trimmed
      val authority =
        afterScheme
          .substringBefore('/')
          .substringBefore('?')
          .substringBefore('#')
          .substringAfterLast('@')
          .substringBefore(':')
          .lowercase(Locale.US)
      return authority.endsWith(".onion")
    }

    fun isOnionHost(url: String): Boolean = isOnionUrlHost(url)

    fun isYouTubeUrl(url: String): Boolean {
      if (url.isBlank()) return false
      val host = extractHostDomain(url)
      return host == "youtube.com" || host.endsWith(".youtube.com") || host == "youtu.be"
    }

    fun isWatchOrShortsVideoUrl(url: String): Boolean {
      if (url.isBlank()) return false
      return runCatching {
        val uri = Uri.parse(url)
        val host = uri.host?.lowercase(Locale.US)?.removePrefix("www.").orEmpty()
        val segs = uri.pathSegments
        when {
          host == "youtu.be" -> segs.firstOrNull()?.length in 6..20
          host == "youtube.com" || host.endsWith(".youtube.com") -> {
            val isWatch =
              segs.firstOrNull() == "watch" &&
                (uri.getQueryParameter("v")?.trim()?.length ?: 0) in 6..20
            val isShortsOrLive =
              segs.size >= 2 &&
                (segs[0] == "shorts" || segs[0] == "live") &&
                segs[1].length in 6..20
            isWatch || isShortsOrLive
          }
          else -> false
        }
      }.getOrDefault(false)
    }

    fun extractYouTubeVideoId(url: String): String? {
      if (url.isBlank()) return null
      return runCatching {
        val uri = Uri.parse(url)
        val host = uri.host?.lowercase(Locale.US)?.removePrefix("www.").orEmpty()
        when {
          host == "youtu.be" -> uri.pathSegments.firstOrNull()?.takeIf { it.length in 6..20 }
          host == "youtube.com" || host.endsWith(".youtube.com") -> {
            uri.getQueryParameter("v")?.trim()?.takeIf { it.length in 6..20 }
              ?: uri.pathSegments.let { segs ->
                if (segs.size >= 2 && (segs[0] == "shorts" || segs[0] == "embed" || segs[0] == "live")) {
                  segs[1].takeIf { it.length in 6..20 }
                } else {
                  null
                }
              }
          }
          else -> null
        }
      }.getOrNull()
    }

    fun isMediaCandidatePage(url: String): Boolean {
      val host = extractHostDomain(url)
      return host == "youtube.com" ||
        host.endsWith(".youtube.com") ||
        host == "youtu.be" ||
        host.endsWith("vimeo.com") ||
        host.endsWith("dailymotion.com") ||
        host.endsWith("twitch.tv") ||
        host.endsWith("tiktok.com") ||
        host.endsWith("x.com") ||
        host.endsWith("twitter.com") ||
        host.endsWith("instagram.com") ||
        host.endsWith("reddit.com")
    }

    fun isSameLogicalPage(urlA: String, urlB: String): Boolean {
      if (urlA.isBlank() || urlB.isBlank()) return false
      if (urlA == urlB) return true
      val ytA = extractYouTubeVideoId(urlA)
      val ytB = extractYouTubeVideoId(urlB)
      if (ytA != null && ytB != null) {
        return ytA == ytB
      }
      return urlA.substringBefore('#') == urlB.substringBefore('#')
    }

    private fun isSniffableGenericMediaUrl(url: String): Boolean {
      val lower = url.lowercase(Locale.US)
      return lower.contains(".m3u8") ||
        lower.contains(".mpd") ||
        lower.contains(".mp4") ||
        lower.contains(".m4v") ||
        lower.contains(".webm") ||
        lower.contains(".mkv") ||
        lower.contains(".mov") ||
        lower.contains(".m4a") ||
        lower.contains(".mp3") ||
        lower.contains(".aac") ||
        lower.contains(".ogg") ||
        lower.contains(".flac") ||
        lower.contains(".opus")
    }

    private val SNIFFABLE_MEDIA_EXTENSIONS =
      arrayOf(
        ".mp4", ".m4v", ".webm", ".mkv", ".mov", ".m3u8", ".mpd",
        ".mp3", ".m4a", ".aac", ".ogg", ".flac", ".opus",
      )

    private val SNIFFABLE_FILE_EXTENSIONS =
      arrayOf(
        ".zip", ".rar", ".7z", ".tar", ".gz", ".apk", ".pdf", ".epub", ".mobi",
        ".iso", ".exe", ".dmg", ".doc", ".docx", ".xls", ".xlsx", ".ppt", ".pptx", ".torrent",
      )

    private fun isSniffableAssetRequest(url: String, headers: Map<String, String>): Boolean {
      val lower = url.lowercase(Locale.US)
      if (!lower.startsWith("http://") && !lower.startsWith("https://")) return false
      if (
        lower.contains("generate_204") ||
          lower.contains("/pixel") ||
          lower.contains("1x1") ||
          lower.contains("/beacon") ||
          lower.contains("/collect?") ||
          lower.contains("favicon") ||
          lower.contains("google-analytics") ||
          lower.contains("doubleclick.net") ||
          lower.contains("googlesyndication") ||
          lower.contains("adservice.")
      ) {
        return false
      }
      val path = lower.substringBefore('?').substringBefore('#')
      val query = lower.substringAfter('?', "").substringBefore('#')
      if (path.endsWith(".css") || path.endsWith(".js") || path.endsWith(".woff2") ||
        path.endsWith(".woff") || path.endsWith(".ttf") || path.endsWith(".svg") ||
        path.endsWith(".ico")
      ) {
        return false
      }
      for (ext in SNIFFABLE_MEDIA_EXTENSIONS) {
        if (path.endsWith(ext) || lower.contains("$ext?")) return true
      }
      for (ext in SNIFFABLE_FILE_EXTENSIONS) {
        if (path.endsWith(ext) || lower.contains("$ext?")) return true
      }
      if (
        path.contains("/load_files") ||
          path.contains("/download") ||
          path.contains("/getfile") ||
          path.contains("/attachment")
      ) {
        return true
      }
      if (
        query.contains("download=") ||
          query.contains("filename=") ||
          query.contains("response-content-disposition") ||
          query.contains("mime=video") ||
          query.contains("mime=audio")
      ) {
        return true
      }
      if (findHeaderIgnoreCase(headers, "Range") != null) {
        return true
      }
      return false
    }

    private fun inferMimeHintFromRequest(url: String, headers: Map<String, String>): String? {
      val accept = findHeaderIgnoreCase(headers, "Accept")?.lowercase(Locale.US)
      if (accept != null) {
        when {
          accept.contains("video/") -> return accept.substringBefore(',').substringBefore(';').trim()
          accept.contains("audio/") -> return accept.substringBefore(',').substringBefore(';').trim()
          accept.contains("application/pdf") -> return "application/pdf"
          accept.contains("application/zip") -> return "application/zip"
          accept.contains("application/vnd.android.package-archive") ->
            return "application/vnd.android.package-archive"
        }
      }
      val path = url.lowercase(Locale.US).substringBefore('?').substringBefore('#')
      return when {
        path.endsWith(".m3u8") -> "application/vnd.apple.mpegurl"
        path.endsWith(".mpd") -> "application/dash+xml"
        path.endsWith(".mp4") || path.endsWith(".m4v") -> "video/mp4"
        path.endsWith(".webm") -> "video/webm"
        path.endsWith(".mkv") -> "video/x-matroska"
        path.endsWith(".mov") -> "video/quicktime"
        path.endsWith(".mp3") -> "audio/mpeg"
        path.endsWith(".m4a") -> "audio/mp4"
        path.endsWith(".aac") -> "audio/aac"
        path.endsWith(".ogg") -> "audio/ogg"
        path.endsWith(".flac") -> "audio/flac"
        path.endsWith(".opus") -> "audio/opus"
        path.endsWith(".pdf") -> "application/pdf"
        path.endsWith(".zip") -> "application/zip"
        path.endsWith(".apk") -> "application/vnd.android.package-archive"
        path.endsWith(".torrent") -> "application/x-bittorrent"
        else -> null
      }
    }

    private fun inferFilenameHintFromUrl(url: String): String? {
      val parsed = runCatching { Uri.parse(url) }.getOrNull() ?: return null
      val queryName =
        parsed.getQueryParameter("filename")
          ?: parsed.getQueryParameter("file")
          ?: parsed.getQueryParameter("name")
      if (!queryName.isNullOrBlank()) {
        return queryName.trim().take(140)
      }
      val segment = parsed.lastPathSegment?.trim()?.takeIf { it.isNotEmpty() } ?: return null
      if (segment.contains('.')) {
        return segment.take(140)
      }
      return null
    }

    private fun parseContentDispositionFilename(contentDisposition: String?): String? {
      val raw = contentDisposition?.trim()?.takeIf { it.isNotEmpty() } ?: return null
      val utf8Match =
        Regex("""filename\*\s*=\s*(?:UTF-8''|utf-8'')([^;\r\n]+)""", RegexOption.IGNORE_CASE)
          .find(raw)
      if (utf8Match != null) {
        val decoded =
          runCatching { java.net.URLDecoder.decode(utf8Match.groupValues[1].trim().trim('"'), "UTF-8") }
            .getOrNull()
        if (!decoded.isNullOrBlank()) return decoded.take(140)
      }
      val plainMatch =
        Regex("""filename\s*=\s*"([^"]+)"|filename\s*=\s*([^;\r\n]+)""", RegexOption.IGNORE_CASE)
          .find(raw)
      val value = plainMatch?.groupValues?.getOrNull(1)?.takeIf { it.isNotBlank() }
        ?: plainMatch?.groupValues?.getOrNull(2)?.trim()?.trim('"')?.takeIf { it.isNotBlank() }
      return value?.take(140)
    }

    private fun isLikelyDirectFileLink(url: String): Boolean {
      val path = url.lowercase(Locale.US).substringBefore('?').substringBefore('#')
      return path.endsWith(".jpg") ||
        path.endsWith(".jpeg") ||
        path.endsWith(".png") ||
        path.endsWith(".webp") ||
        path.endsWith(".gif") ||
        path.endsWith(".svg") ||
        path.endsWith(".avif") ||
        path.endsWith(".pdf") ||
        path.endsWith(".zip") ||
        path.endsWith(".7z") ||
        path.endsWith(".rar") ||
        path.endsWith(".tar.gz") ||
        path.endsWith(".apk") ||
        path.endsWith(".iso")
    }

    private fun inferResourceTypeCode(request: WebResourceRequest, url: String): Int {
      if (request.isForMainFrame) return NativeRustBridge.ADBLOCK_TYPE_DOCUMENT
      val accept = request.requestHeaders?.get("Accept")
      val pathEnd =
        url.indexOf('?').let { q ->
          val h = url.indexOf('#')
          when {
            q >= 0 && h >= 0 -> minOf(q, h)
            q >= 0 -> q
            h >= 0 -> h
            else -> url.length
          }
        }
      return when {
        accept != null && accept.contains("text/css", ignoreCase = true) ->
          NativeRustBridge.ADBLOCK_TYPE_STYLESHEET
        endsWithIgnoreCase(url, pathEnd, ".css") ->
          NativeRustBridge.ADBLOCK_TYPE_STYLESHEET
        accept != null && accept.contains("image/", ignoreCase = true) ->
          NativeRustBridge.ADBLOCK_TYPE_IMAGE
        endsWithIgnoreCase(url, pathEnd, ".png") ||
          endsWithIgnoreCase(url, pathEnd, ".jpg") ||
          endsWithIgnoreCase(url, pathEnd, ".jpeg") ||
          endsWithIgnoreCase(url, pathEnd, ".webp") ||
          endsWithIgnoreCase(url, pathEnd, ".gif") ||
          endsWithIgnoreCase(url, pathEnd, ".svg") ->
          NativeRustBridge.ADBLOCK_TYPE_IMAGE
        endsWithIgnoreCase(url, pathEnd, ".js") ->
          NativeRustBridge.ADBLOCK_TYPE_SCRIPT
        endsWithIgnoreCase(url, pathEnd, ".woff2") ||
          endsWithIgnoreCase(url, pathEnd, ".woff") ||
          endsWithIgnoreCase(url, pathEnd, ".ttf") ->
          NativeRustBridge.ADBLOCK_TYPE_FONT
        endsWithIgnoreCase(url, pathEnd, ".m3u8") ||
          endsWithIgnoreCase(url, pathEnd, ".mpd") ||
          endsWithIgnoreCase(url, pathEnd, ".mp4") ||
          endsWithIgnoreCase(url, pathEnd, ".webm") ||
          endsWithIgnoreCase(url, pathEnd, ".mkv") ||
          endsWithIgnoreCase(url, pathEnd, ".mov") ||
          endsWithIgnoreCase(url, pathEnd, ".m4a") ||
          endsWithIgnoreCase(url, pathEnd, ".mp3") ||
          endsWithIgnoreCase(url, pathEnd, ".flac") ||
          endsWithIgnoreCase(url, pathEnd, ".opus") ->
          NativeRustBridge.ADBLOCK_TYPE_MEDIA
        (accept != null && accept.contains("application/json", ignoreCase = true)) ||
          request.requestHeaders?.get("X-Requested-With") != null ->
          NativeRustBridge.ADBLOCK_TYPE_XHR
        accept != null && accept.contains("text/html", ignoreCase = true) ->
          NativeRustBridge.ADBLOCK_TYPE_SUBDOCUMENT
        else -> NativeRustBridge.ADBLOCK_TYPE_OTHER
      }
    }

    private fun endsWithIgnoreCase(url: String, endIndex: Int, suffix: String): Boolean {
      val sLen = suffix.length
      if (endIndex < sLen) return false
      return url.regionMatches(endIndex - sLen, suffix, 0, sLen, ignoreCase = true)
    }

    internal fun findRequestHeaderIgnoreCase(
      headers: Map<String, String>?,
      targetName: String,
    ): String? {
      if (headers.isNullOrEmpty()) return null
      headers[targetName]?.let { return it }
      for ((key, value) in headers) {
        if (key.equals(targetName, ignoreCase = true)) {
          return value
        }
      }
      return null
    }

    internal fun buildBlockedCorsHeaders(
      origin: String?,
      requestHeaders: String? = null,
    ): Map<String, String> {
      val cleanOrigin = origin?.trim()
      val cleanReqHeaders = requestHeaders?.trim()?.takeIf { it.isNotEmpty() }
      val allowHeaders = cleanReqHeaders ?: DEFAULT_ALLOWED_CORS_HEADERS
      if (!cleanOrigin.isNullOrEmpty() && !cleanOrigin.equals("null", ignoreCase = true)) {
        return mapOf(
          "Access-Control-Allow-Origin" to cleanOrigin,
          "Access-Control-Allow-Credentials" to "true",
          "Access-Control-Allow-Methods" to "GET, POST, OPTIONS, HEAD",
          "Access-Control-Allow-Headers" to allowHeaders,
          "Access-Control-Max-Age" to "86400",
          "Vary" to "Origin, Access-Control-Request-Headers",
          "Cache-Control" to "no-store",
        )
      }
      return if (cleanReqHeaders == null) {
        DEFAULT_BLOCKED_CORS_HEADERS
      } else {
        mapOf(
          "Access-Control-Allow-Origin" to "*",
          "Access-Control-Allow-Methods" to "GET, POST, OPTIONS, HEAD",
          "Access-Control-Allow-Headers" to allowHeaders,
          "Access-Control-Max-Age" to "86400",
          "Vary" to "Origin, Access-Control-Request-Headers",
          "Cache-Control" to "no-store",
        )
      }
    }

    internal fun isBlockedYouTubeAdTelemetryUrl(url: String): Boolean {
      val lower = url.lowercase(Locale.US)
      return lower.contains("/ytcs/adinteraction") ||
        lower.contains("/ytcs/adview") ||
        lower.contains("/pcs/activeview") ||
        lower.contains("/pagead/") ||
        lower.contains("/api/stats/ads") ||
        lower.contains("/ptracking") ||
        lower.contains("/get_midroll_info")
    }

    internal fun buildBlockedCorsResponse(request: WebResourceRequest?): WebResourceResponse {
      val reqHeaders = request?.requestHeaders
      val origin = findRequestHeaderIgnoreCase(reqHeaders, "Origin")
      val allowReqHeaders =
        findRequestHeaderIgnoreCase(reqHeaders, "Access-Control-Request-Headers")
      return WebResourceResponse(
        "text/plain",
        "utf-8",
        200,
        "OK",
        buildBlockedCorsHeaders(origin = origin, requestHeaders = allowReqHeaders),
        ByteArrayInputStream(EMPTY_BYTES),
      )
    }

    private fun sanitizeFileName(raw: String): String {
      val base = File(raw.ifBlank { "download_${System.currentTimeMillis()}.bin" }).name
      val cleaned = base.replace(Regex("""[^A-Za-z0-9._\- ()]"""), "_").trim('.')
      return cleaned.ifBlank { "download_${System.currentTimeMillis()}.bin" }.take(128)
    }
  }
}

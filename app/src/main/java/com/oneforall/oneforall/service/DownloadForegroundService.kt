package com.oneforall.oneforall.service

import android.Manifest
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.app.Service
import android.content.BroadcastReceiver
import android.content.Context
import android.content.Intent
import android.content.IntentFilter
import android.content.pm.PackageManager
import android.content.pm.ServiceInfo
import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import android.net.wifi.WifiManager
import android.os.Build
import android.os.IBinder
import android.os.PowerManager
import android.os.SystemClock
import android.util.Log
import androidx.core.app.NotificationCompat
import androidx.core.app.ServiceCompat
import androidx.core.content.ContextCompat
import com.oneforall.oneforall.OneForAllApp
import com.oneforall.oneforall.R
import com.oneforall.oneforall.bridge.YtDlpEngineBridge
import com.oneforall.oneforall.nativebridge.AndroidMediaMuxerBridge
import com.oneforall.oneforall.nativebridge.EngineSnapshotDto
import com.oneforall.oneforall.nativebridge.NativeRustBridge
import com.oneforall.oneforall.ui.Formatters
import com.oneforall.oneforall.ui.MainActivity
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch

/**
 * Thin Android [Service] (`foregroundServiceType="dataSync"`) keeping the Rust native
 * downloader alive across screen-off / Doze transitions with:
 * - Non-ref-counted [PowerManager.PARTIAL_WAKE_LOCK] (`OneForAll:ScreenOffDownloadWakeLock`)
 *   with a rolling 12-minute cap renewed every 10 minutes while downloads remain active.
 * - Low-latency [WifiManager.WifiLock] (`WIFI_MODE_FULL_LOW_LATENCY` on API 29+).
 * - Lock-screen visible (`VISIBILITY_PUBLIC`) ongoing notification showing active count,
 *   live aggregate speed, progress bar, and ETA.
 * - [ConnectivityManager.NetworkCallback] waking Rust sockets via
 *   [NativeRustBridge.safeOnNetworkAvailable] whenever connectivity returns or changes.
 * - [Intent.ACTION_SCREEN_OFF] [BroadcastReceiver] honoring Rust's persisted
 *   `continue_downloads_screen_off` setting.
 *
 * Resource-safety invariant:
 * Every lock, network callback, and broadcast receiver is deterministically released/unregistered
 * inside `try/finally` when active downloads drop to 0 (locks) and in [stopSelfCleanly] /
 * [onDestroy] (locks + callbacks + receivers).
 */
class DownloadForegroundService : Service() {
  private val serviceScope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
  private val isInForeground = AtomicBoolean(false)
  private val idleTicksCounter = AtomicInteger(0)
  private val lastNetworkWakeNotifyMs = AtomicLong(0L)
  private val lastActiveSeenMs = AtomicLong(0L)
  private val lastNotificationMs = AtomicLong(0L)
  @Volatile private var lastNotificationMode: String = ""
  private val lockGuard = Any()
  private val resourceGuard = Any()

  private var monitorJob: Job? = null
  private var wakeLock: PowerManager.WakeLock? = null
  private var wifiLock: WifiManager.WifiLock? = null
  private var lastWakeAcquireMs: Long = 0L

  private var connectivityManager: ConnectivityManager? = null
  private var networkCallback: ConnectivityManager.NetworkCallback? = null
  private var screenOffReceiver: BroadcastReceiver? = null
  @Volatile private var lastNetworkHandle: Long = -1L
  @Volatile private var lastTransportKey: String = ""

  private val contentPendingIntent: PendingIntent by lazy {
    val openIntent =
      Intent(this, MainActivity::class.java).apply {
        flags = Intent.FLAG_ACTIVITY_SINGLE_TOP or Intent.FLAG_ACTIVITY_CLEAR_TOP
      }
    PendingIntent.getActivity(
      this,
      0,
      openIntent,
      PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
    )
  }

  private val pauseAllPendingIntent: PendingIntent by lazy {
    actionPendingIntent(ACTION_PAUSE_ALL, 1)
  }

  private val resumeAllPendingIntent: PendingIntent by lazy {
    actionPendingIntent(ACTION_RESUME_ALL, 2)
  }

  override fun onCreate() {
    super.onCreate()
    isServiceRunning.set(true)
    activeInstance = this
    ensureNotificationChannelOnce()
    registerNetworkCallbackIfNeeded()
    registerScreenOffReceiverIfNeeded()
  }

  override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
    ensureNotificationChannelOnce()
    val action = intent?.action

    if (action == ACTION_STOP) {
      stopSelfCleanly()
      return START_NOT_STICKY
    }

    // Always satisfy startForegroundService() immediately with dataSync foreground priority.
    ensureForegroundPromoted(EngineSnapshotDto())
    registerNetworkCallbackIfNeeded()
    registerScreenOffReceiverIfNeeded()

    when (action) {
      ACTION_PAUSE_ALL -> {
        serviceScope.launch {
          (application as? OneForAllApp)?.awaitNativeCoreReady()
          val snap = NativeRustBridge.safeGetSnapshot()
          pauseActiveTasks(snap)
          val updated = NativeRustBridge.safeGetSnapshot()
          if (countActiveDownloads(updated) == 0) {
            lastActiveSeenMs.set(0L)
            releaseLocks("user paused all")
          }
          updateNotification(updated, force = true)
        }
      }
      ACTION_RESUME_ALL -> {
        idleTicksCounter.set(0)
        lastActiveSeenMs.set(SystemClock.elapsedRealtime())
        serviceScope.launch {
          (application as? OneForAllApp)?.awaitNativeCoreReady()
          acquireLocksIfNeeded("resume all")
          val snap = NativeRustBridge.safeGetSnapshot()
          snap.tasks
            .filter { it.isPaused && !it.internalHidden }
            .ifEmpty { snap.tasks.filter { it.isPaused } }
            .forEach { NativeRustBridge.safePauseResume(it.id) }
          updateNotification(NativeRustBridge.safeGetSnapshot(), force = true)
        }
      }
      else -> {
        idleTicksCounter.set(0)
        lastActiveSeenMs.set(SystemClock.elapsedRealtime())
        serviceScope.launch {
          (application as? OneForAllApp)?.awaitNativeCoreReady()
          acquireLocksIfNeeded("download active")
        }
      }
    }

    startProgressMonitor()
    return START_NOT_STICKY
  }

  override fun onBind(intent: Intent?): IBinder? = null

  /**
   * Android 15+ caps background dataSync time. The service must stop within seconds of this
   * callback or the system crashes the app, so stop first and pause tasks off the main thread.
   */
  override fun onTimeout(startId: Int, fgsType: Int) {
    Log.w(TAG, "dataSync time limit reached; pausing downloads")
    CoroutineScope(Dispatchers.IO).launch {
      (application as? OneForAllApp)?.awaitNativeCoreReady()
      pauseActiveTasks(NativeRustBridge.safeGetSnapshot())
    }
    stopSelfCleanly()
    postTimeLimitNotification()
  }

  private fun postTimeLimitNotification() {
    val notification =
      NotificationCompat.Builder(this, buildNotification(EngineSnapshotDto()).channelId.orEmpty())
        .setSmallIcon(android.R.drawable.stat_sys_warning)
        .setContentTitle(getString(R.string.notif_time_limit_title))
        .setContentText(getString(R.string.notif_time_limit_text))
        .setContentIntent(
          packageManager.getLaunchIntentForPackage(packageName)?.let {
            PendingIntent.getActivity(this, 0, it, PendingIntent.FLAG_IMMUTABLE)
          }
        )
        .setAutoCancel(true)
        .build()
    runCatching {
      getSystemService(NotificationManager::class.java)?.notify(NOTIFICATION_ID + 1, notification)
    }.onFailure { Log.w(TAG, "time-limit notification failed: ${it.message}") }
  }

  override fun onDestroy() {
    try {
      activeInstance = null
      isServiceRunning.set(false)
      isInForeground.set(false)
      monitorJob?.cancel()
      monitorJob = null
      serviceScope.cancel()
    } finally {
      try {
        unregisterScreenOffReceiver()
      } finally {
        try {
          unregisterNetworkCallback()
        } finally {
          releaseLocks("onDestroy")
        }
      }
    }
    super.onDestroy()
  }

  internal fun onSyncRequested() {
    idleTicksCounter.set(0)
    lastActiveSeenMs.set(SystemClock.elapsedRealtime())
    ensureForegroundPromoted(EngineSnapshotDto())
    registerNetworkCallbackIfNeeded()
    registerScreenOffReceiverIfNeeded()
    serviceScope.launch {
      (application as? OneForAllApp)?.awaitNativeCoreReady()
      acquireLocksIfNeeded("sync requested")
    }
    startProgressMonitor()
  }

  private fun isTaskInFlight(task: com.oneforall.oneforall.nativebridge.DownloadTaskDto): Boolean {
    if (task.isActive || task.isMuxing) return true
    val st = task.status.lowercase()
    if (st in ACTIVE_TASK_STATUSES) return true
    if (task.isPaused || task.isCompleted || task.isFailed) return false
    return task.segments.any { seg -> seg.status.lowercase() in IN_FLIGHT_SEGMENT_STATUSES }
  }

  private fun countActiveDownloads(snapshot: EngineSnapshotDto): Int {
    val visibleActive = snapshot.tasks.count { !it.internalHidden && isTaskInFlight(it) }
    val anyActive = snapshot.tasks.count { isTaskInFlight(it) }
    val pendingMuxCount = snapshot.tasks.count { AndroidMediaMuxerBridge.isTaskPendingMux(it) }
    val taskActive = maxOf(if (visibleActive > 0) visibleActive else anyActive, pendingMuxCount)
    return maxOf(snapshot.activeDownloads, taskActive, AndroidMediaMuxerBridge.activeMuxCount())
  }

  private fun pauseActiveTasks(snapshot: EngineSnapshotDto) {
    val targets =
      snapshot.tasks
        .filter { !it.internalHidden && it.isActive }
        .ifEmpty { snapshot.tasks.filter { it.isActive } }
    targets.forEach { task ->
      YtDlpEngineBridge.cancelProcess("dl_${task.id}")
      task.childTaskId?.takeIf { it.isNotBlank() }?.let { childId ->
        YtDlpEngineBridge.cancelProcess("dl_$childId")
      }
      NativeRustBridge.safePauseResume(task.id)
    }
  }

  private fun dispatchPendingMuxes(snapshot: EngineSnapshotDto): Int {
    return AndroidMediaMuxerBridge.launchPendingMuxJobs(
      context = applicationContext,
      scope = serviceScope,
      tasks = snapshot.tasks,
    ) { _, outcome ->
      if (outcome.ok) {
        Log.i(TAG, "Background MediaMuxer completed -> ${outcome.outputPath}")
      } else {
        Log.e(TAG, "Background MediaMuxer failed -> ${outcome.errorMessage}")
      }
      val updated = NativeRustBridge.safeGetSnapshot()
      if (countActiveDownloads(updated) == 0 && !AndroidMediaMuxerBridge.hasActiveMuxJobs()) {
        val lastSeen = lastActiveSeenMs.get()
        if (lastSeen > 0L && (SystemClock.elapsedRealtime() - lastSeen) >= LOCK_RELEASE_DEBOUNCE_MS) {
          releaseLocks("muxing finished and active work = 0")
        }
      }
      updateNotification(updated, force = true)
    }
  }

  private fun startProgressMonitor() {
    if (monitorJob?.isActive == true) return
    monitorJob =
      serviceScope.launch {
        (application as? OneForAllApp)?.awaitNativeCoreReady()
        // Allow initial startForeground() Binder transaction to settle before first notify() update
        delay(250L)
        var lastNotifiedVersion = Long.MIN_VALUE
        var lastActiveCount = 1
        var lastHasPaused = false

        while (isActive) {
          val version = NativeRustBridge.safeGetStateVersion()
          val hasOngoingMux = AndroidMediaMuxerBridge.hasActiveMuxJobs()
          if (version <= 0L || version != lastNotifiedVersion || hasOngoingMux) {
            val snapshot = NativeRustBridge.safeGetSnapshot()
            if (version > 0L) {
              lastNotifiedVersion = version
            }

            // Always hand off any Rust pending_mux tasks immediately in the background service
            // regardless of which Compose tab is visible or whether the screen is off.
            val newlyLaunchedMux = dispatchPendingMuxes(snapshot)
            val activeCount =
              maxOf(
                countActiveDownloads(snapshot),
                if (newlyLaunchedMux > 0) newlyLaunchedMux else 0,
              )
            val hasPaused = snapshot.tasks.any { it.isPaused }
            lastActiveCount = activeCount
            lastHasPaused = hasPaused

            if (activeCount > 0) {
              idleTicksCounter.set(0)
              lastActiveSeenMs.set(SystemClock.elapsedRealtime())
              acquireLocksIfNeeded("active=$activeCount, muxing=${AndroidMediaMuxerBridge.activeMuxCount()}")
              refreshWakeLockIfNeeded()
              updateNotification(snapshot)
            } else {
              val nowMs = SystemClock.elapsedRealtime()
              val lastSeen = lastActiveSeenMs.get()
              val inGraceWindow = lastSeen > 0L && (nowMs - lastSeen) < LOCK_RELEASE_DEBOUNCE_MS
              if (inGraceWindow) {
                idleTicksCounter.set(0)
                refreshWakeLockIfNeeded()
              } else {
                releaseLocks("active downloads & muxing = 0 (after ${LOCK_RELEASE_DEBOUNCE_MS}ms grace)")
                if (hasPaused) {
                  idleTicksCounter.set(0)
                  updateNotification(snapshot, force = true)
                } else if (idleTicksCounter.incrementAndGet() >= IDLE_SHUTDOWN_TICKS) {
                  stopSelfCleanly()
                  break
                }
              }
            }
          } else if (lastActiveCount > 0) {
            idleTicksCounter.set(0)
            lastActiveSeenMs.set(SystemClock.elapsedRealtime())
            refreshWakeLockIfNeeded()
          } else {
            val nowMs = SystemClock.elapsedRealtime()
            val lastSeen = lastActiveSeenMs.get()
            val inGraceWindow = lastSeen > 0L && (nowMs - lastSeen) < LOCK_RELEASE_DEBOUNCE_MS
            if (inGraceWindow) {
              idleTicksCounter.set(0)
              refreshWakeLockIfNeeded()
            } else {
              releaseLocks("active downloads & muxing = 0 (after ${LOCK_RELEASE_DEBOUNCE_MS}ms grace)")
              if (lastHasPaused) {
                idleTicksCounter.set(0)
              } else if (idleTicksCounter.incrementAndGet() >= IDLE_SHUTDOWN_TICKS) {
                stopSelfCleanly()
                break
              }
            }
          }
          delay(MONITOR_POLL_INTERVAL_MS)
        }
      }
  }

  private fun buildTransportKey(network: Network, caps: NetworkCapabilities): String =
    "${network.networkHandle}:${caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)}:" +
      "${caps.hasTransport(NetworkCapabilities.TRANSPORT_CELLULAR)}:" +
      "${caps.hasTransport(NetworkCapabilities.TRANSPORT_VPN)}:" +
      "${caps.hasCapability(NetworkCapabilities.NET_CAPABILITY_VALIDATED)}"

  private fun registerNetworkCallbackIfNeeded() {
    synchronized(resourceGuard) {
      if (networkCallback != null) return
      val cm = applicationContext.getSystemService(ConnectivityManager::class.java) ?: return

      // Seed current active validated network so initial callback delivery upon service bind
      // never forces an unnecessary mid-download QUIC connection migration rebind.
      val activeNet = runCatching { cm.activeNetwork }.getOrNull()
      val activeCaps = activeNet?.let { runCatching { cm.getNetworkCapabilities(it) }.getOrNull() }
      if (
        activeNet != null &&
          activeCaps != null &&
          activeCaps.hasCapability(NetworkCapabilities.NET_CAPABILITY_VALIDATED)
      ) {
        lastNetworkHandle = activeNet.networkHandle
        lastTransportKey = buildTransportKey(activeNet, activeCaps)
      } else {
        lastNetworkHandle = -1L
        lastTransportKey = ""
      }

      val callback =
        object : ConnectivityManager.NetworkCallback() {
          override fun onAvailable(network: Network) {
            val handle = network.networkHandle
            val shouldNotify =
              synchronized(resourceGuard) {
                if (handle == lastNetworkHandle) {
                  false
                } else {
                  lastNetworkHandle = handle
                  val caps = runCatching { cm.getNetworkCapabilities(network) }.getOrNull()
                  if (
                    caps != null &&
                      caps.hasCapability(NetworkCapabilities.NET_CAPABILITY_VALIDATED)
                  ) {
                    lastTransportKey = buildTransportKey(network, caps)
                    true
                  } else {
                    lastTransportKey = ""
                    caps == null
                  }
                }
              }
            if (shouldNotify) {
              notifyRustNetworkAvailable("onAvailable")
            }
          }

          override fun onCapabilitiesChanged(
            network: Network,
            networkCapabilities: NetworkCapabilities,
          ) {
            val validated =
              networkCapabilities.hasCapability(NetworkCapabilities.NET_CAPABILITY_VALIDATED)
            val transportKey = buildTransportKey(network, networkCapabilities)
            val shouldNotify =
              synchronized(resourceGuard) {
                if (transportKey != lastTransportKey && validated) {
                  lastNetworkHandle = network.networkHandle
                  lastTransportKey = transportKey
                  true
                } else {
                  false
                }
              }
            if (shouldNotify) {
              notifyRustNetworkAvailable("onCapabilitiesChanged")
            }
          }

          override fun onLost(network: Network) {
            synchronized(resourceGuard) {
              if (lastNetworkHandle == -1L || network.networkHandle == lastNetworkHandle) {
                lastNetworkHandle = -1L
                lastTransportKey = ""
              }
            }
          }
        }
      runCatching {
        cm.registerDefaultNetworkCallback(callback)
        connectivityManager = cm
        networkCallback = callback
      }.onFailure { err ->
        lastNetworkHandle = -1L
        lastTransportKey = ""
        Log.w(TAG, "registerDefaultNetworkCallback failed: ${err.message}")
      }
    }
  }

  private fun notifyRustNetworkAvailable(trigger: String) {
    val nowMs = SystemClock.elapsedRealtime()
    val prevMs = lastNetworkWakeNotifyMs.get()
    if (nowMs - prevMs < NETWORK_NOTIFY_DEBOUNCE_MS) return
    if (!lastNetworkWakeNotifyMs.compareAndSet(prevMs, nowMs)) return

    serviceScope.launch {
      val ready = (application as? OneForAllApp)?.awaitNativeCoreReady() ?: false
      if (!ready) return@launch
      val rc = NativeRustBridge.safeOnNetworkAvailable()
      Log.i(TAG, "Notified Rust network available ($trigger, rc=$rc)")
    }
  }

  private fun unregisterNetworkCallback() {
    synchronized(resourceGuard) {
      val cb = networkCallback
      val cm = connectivityManager
      networkCallback = null
      connectivityManager = null
      lastNetworkHandle = -1L
      lastTransportKey = ""
      if (cb != null && cm != null) {
        runCatching { cm.unregisterNetworkCallback(cb) }
          .onFailure { err -> Log.w(TAG, "unregisterNetworkCallback warning: ${err.message}") }
      }
    }
  }

  private fun registerScreenOffReceiverIfNeeded() {
    synchronized(resourceGuard) {
      if (screenOffReceiver != null) return
      val receiver =
        object : BroadcastReceiver() {
          override fun onReceive(context: Context?, intent: Intent?) {
            if (intent?.action != Intent.ACTION_SCREEN_OFF) return
            handleScreenOffEvent()
          }
        }
      runCatching {
        ContextCompat.registerReceiver(
          this,
          receiver,
          IntentFilter(Intent.ACTION_SCREEN_OFF),
          ContextCompat.RECEIVER_NOT_EXPORTED,
        )
        screenOffReceiver = receiver
      }.onFailure { err ->
        Log.w(TAG, "registerReceiver(ACTION_SCREEN_OFF) failed: ${err.message}")
      }
    }
  }

  private fun handleScreenOffEvent() {
    serviceScope.launch {
      val ready = (application as? OneForAllApp)?.awaitNativeCoreReady() ?: false
      if (!ready) return@launch
      val snapshot = NativeRustBridge.safeGetSnapshot()
      val activeCount = countActiveDownloads(snapshot)
      val nowMs = SystemClock.elapsedRealtime()
      val lastSeen = lastActiveSeenMs.get()
      val inGraceWindow = lastSeen > 0L && (nowMs - lastSeen) < LOCK_RELEASE_DEBOUNCE_MS
      if (activeCount <= 0 && !inGraceWindow) {
        releaseLocks("screen_off no active downloads")
        return@launch
      }

      if (activeCount > 0) {
        lastActiveSeenMs.set(nowMs)
      }
      acquireLocksIfNeeded("screen_off")
      refreshWakeLockIfNeeded(forceRenew = true)
      updateNotification(snapshot, force = true)
      Log.i(
        TAG,
        "DownloadFgService: Screen OFF — maintaining active background downloads (count=$activeCount, grace=$inGraceWindow)",
      )
    }
  }

  private fun unregisterScreenOffReceiver() {
    synchronized(resourceGuard) {
      val receiver = screenOffReceiver
      screenOffReceiver = null
      if (receiver != null) {
        runCatching { unregisterReceiver(receiver) }
          .onFailure { err -> Log.w(TAG, "unregisterReceiver warning: ${err.message}") }
      }
    }
  }

  private fun ensureForegroundPromoted(snapshot: EngineSnapshotDto) {
    if (!isInForeground.compareAndSet(false, true)) return
    val notification = buildNotification(snapshot)
    val serviceType =
      if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
        ServiceInfo.FOREGROUND_SERVICE_TYPE_DATA_SYNC
      } else {
        0
      }
    runCatching {
      ServiceCompat.startForeground(this, NOTIFICATION_ID, notification, serviceType)
      Log.i(TAG, "Foreground dataSync mode activated (notifId=$NOTIFICATION_ID)")
    }.onFailure { err ->
      isInForeground.set(false)
      Log.w(TAG, "startForeground failed: ${err.message}")
    }
  }

  private fun acquireLocksIfNeeded(reason: String) {
    synchronized(lockGuard) {
      var newlyAcquired = false
      val nowMs = SystemClock.elapsedRealtime()

      val currentWake = wakeLock
      if (currentWake == null || !currentWake.isHeld) {
        runCatching {
          val pm = applicationContext.getSystemService(PowerManager::class.java)
          if (pm != null) {
            val wl =
              currentWake
                ?: pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, WAKE_LOCK_TAG).apply {
                  setReferenceCounted(false)
                }
            wl.acquire(WAKE_LOCK_TIMEOUT_MS)
            wakeLock = wl
            lastWakeAcquireMs = nowMs
            newlyAcquired = true
          }
        }.onFailure { err ->
          Log.w(TAG, "Failed to acquire WakeLock: ${err.message}")
        }
      }

      val currentWifi = wifiLock
      if (currentWifi == null || !currentWifi.isHeld) {
        runCatching {
          val wm = applicationContext.getSystemService(WifiManager::class.java)
          if (wm != null) {
            val lockMode =
              if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                WifiManager.WIFI_MODE_FULL_LOW_LATENCY
              } else {
                @Suppress("DEPRECATION")
                WifiManager.WIFI_MODE_FULL_HIGH_PERF
              }
            val wfl =
              currentWifi
                ?: wm.createWifiLock(lockMode, WIFI_LOCK_TAG).apply {
                  setReferenceCounted(false)
                }
            wfl.acquire()
            wifiLock = wfl
            newlyAcquired = true
          }
        }.onFailure { err ->
          Log.w(TAG, "Failed to acquire WifiLock: ${err.message}")
        }
      }

      if (newlyAcquired) {
        Log.i(
          TAG,
          "Acquired WakeLock=${wakeLock?.isHeld == true} & WifiLock=${wifiLock?.isHeld == true} ($reason)",
        )
      }
    }
  }

  private fun refreshWakeLockIfNeeded(forceRenew: Boolean = false) {
    synchronized(lockGuard) {
      val wl = wakeLock ?: return
      val nowMs = SystemClock.elapsedRealtime()
      if (forceRenew || !wl.isHeld || (nowMs - lastWakeAcquireMs) >= WAKE_LOCK_REFRESH_INTERVAL_MS) {
        runCatching {
          wl.acquire(WAKE_LOCK_TIMEOUT_MS)
          lastWakeAcquireMs = nowMs
        }.onFailure { err ->
          Log.w(TAG, "WakeLock renewal warning: ${err.message}")
        }
      }
    }
  }

  private fun releaseLocks(reason: String) {
    synchronized(lockGuard) {
      var releasedWake = false
      var releasedWifi = false

      val wl = wakeLock
      if (wl != null) {
        try {
          if (wl.isHeld) {
            wl.release()
            releasedWake = true
          }
        } catch (err: Throwable) {
          Log.w(TAG, "WakeLock release warning: ${err.message}")
        } finally {
          wakeLock = null
          lastWakeAcquireMs = 0L
        }
      }

      val wfl = wifiLock
      if (wfl != null) {
        try {
          if (wfl.isHeld) {
            wfl.release()
            releasedWifi = true
          }
        } catch (err: Throwable) {
          Log.w(TAG, "WifiLock release warning: ${err.message}")
        } finally {
          wifiLock = null
        }
      }

      if (releasedWake || releasedWifi) {
        Log.i(
          TAG,
          "Released WakeLock=$releasedWake & WifiLock=$releasedWifi ($reason)",
        )
      }
    }
  }

  private fun detectNotificationMode(snapshot: EngineSnapshotDto): String {
    val activeTasks =
      snapshot.tasks
        .filter { !it.internalHidden && isTaskInFlight(it) }
        .ifEmpty { snapshot.tasks.filter { isTaskInFlight(it) } }
    val hasActiveMux =
      activeTasks.any {
        it.isMuxing || AndroidMediaMuxerBridge.muxingInProgress.contains(it.id)
      } || AndroidMediaMuxerBridge.hasActiveMuxJobs()
    if (hasActiveMux && snapshot.totalSpeedBps <= 0L) return "muxing"
    if (activeTasks.isNotEmpty() || snapshot.activeDownloads > 0) {
      val waitingTor =
        activeTasks.any { t ->
          val st = t.status.lowercase()
          val err = t.errorMessage?.lowercase().orEmpty()
          st == "waiting_for_tor" ||
            st == "waitingfortor" ||
            (snapshot.totalSpeedBps <= 0L && (err.contains("orbot") || err.contains("waiting for tor")))
        }
      if (waitingTor && snapshot.totalSpeedBps <= 0L) return "waiting_tor"
      val retrying =
        activeTasks.any { t ->
          t.status.equals("retrying", ignoreCase = true) ||
            (snapshot.totalSpeedBps <= 0L &&
              t.segments.isNotEmpty() &&
              t.segments.all { it.status.equals("retrying", ignoreCase = true) || it.status.equals("idle", ignoreCase = true) || it.status.equals("completed", ignoreCase = true) } &&
              t.segments.any { it.status.equals("retrying", ignoreCase = true) })
        }
      if (retrying && snapshot.totalSpeedBps <= 0L) return "retrying"
      return "downloading"
    }
    return "paused"
  }

  private fun updateNotification(snapshot: EngineSnapshotDto, force: Boolean = false) {
    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
      val granted =
        ContextCompat.checkSelfPermission(this, Manifest.permission.POST_NOTIFICATIONS) ==
          PackageManager.PERMISSION_GRANTED
      if (!granted) return
    }
    val mode = detectNotificationMode(snapshot)
    val nowMs = SystemClock.elapsedRealtime()
    val prevMs = lastNotificationMs.get()
    val modeChanged = mode != lastNotificationMode
    if (!force && !modeChanged && prevMs > 0L && (nowMs - prevMs) < NOTIFICATION_THROTTLE_MS) {
      return
    }
    lastNotificationMode = mode
    lastNotificationMs.set(nowMs)
    val nm = getSystemService(NotificationManager::class.java) ?: return
    runCatching {
      nm.notify(NOTIFICATION_ID, buildNotification(snapshot))
    }.onFailure { err ->
      Log.w(TAG, "NotificationManager.notify failed: ${err.message}")
    }
  }

  private fun stopSelfCleanly() {
    isServiceRunning.set(false)
    activeInstance = null
    monitorJob?.cancel()
    monitorJob = null
    try {
      unregisterScreenOffReceiver()
    } finally {
      try {
        unregisterNetworkCallback()
      } finally {
        try {
          releaseLocks("stopping foreground service")
        } finally {
          if (isInForeground.compareAndSet(true, false)) {
            runCatching {
              ServiceCompat.stopForeground(this, ServiceCompat.STOP_FOREGROUND_REMOVE)
              Log.i(TAG, "Exited foreground dataSync mode")
            }
          }
          runCatching { stopSelf() }
        }
      }
    }
  }

  private fun buildNotification(snapshot: EngineSnapshotDto): Notification {
    val activeTasks =
      snapshot.tasks
        .filter { !it.internalHidden && isTaskInFlight(it) }
        .ifEmpty { snapshot.tasks.filter { isTaskInFlight(it) } }
    val pausedTasks =
      snapshot.tasks
        .filter { !it.internalHidden && it.isPaused }
        .ifEmpty { snapshot.tasks.filter { it.isPaused } }
    val muxingTasks =
      snapshot.tasks.filter {
        !it.internalHidden &&
          (it.isMuxing || AndroidMediaMuxerBridge.muxingInProgress.contains(it.id))
      }
    val hasActiveMux = muxingTasks.isNotEmpty() || AndroidMediaMuxerBridge.hasActiveMuxJobs()
    val isDownloading = activeTasks.isNotEmpty() || snapshot.activeDownloads > 0 || hasActiveMux
    val activeCount = maxOf(activeTasks.size, snapshot.activeDownloads, AndroidMediaMuxerBridge.activeMuxCount())
    val mode = detectNotificationMode(snapshot)

    val title =
      when {
        mode == "muxing" ->
          getString(R.string.notif_muxing_title, maxOf(muxingTasks.size, AndroidMediaMuxerBridge.activeMuxCount()))
        mode == "waiting_tor" ->
          getString(R.string.notif_waiting_tor_title, activeCount.coerceAtLeast(1))
        mode == "retrying" ->
          getString(R.string.notif_retrying_title, activeCount.coerceAtLeast(1))
        isDownloading ->
          getString(
            R.string.notif_downloading_title,
            activeCount,
            Formatters.formatSpeed(snapshot.totalSpeedBps),
          )
        else -> getString(R.string.notif_paused_title)
      }

    val totalBytes = activeTasks.sumOf { it.totalBytes.coerceAtLeast(0L) }
    val downloadedBytes = activeTasks.sumOf { it.downloadedBytes.coerceAtLeast(0L) }
    val etaSeconds =
      if (isDownloading && !hasActiveMux && totalBytes > downloadedBytes && snapshot.totalSpeedBps > 0L) {
        ((totalBytes - downloadedBytes) / snapshot.totalSpeedBps).coerceAtLeast(1L)
      } else {
        -1L
      }

    val baseSubtitle =
      when {
        muxingTasks.size == 1 && snapshot.totalSpeedBps <= 0L -> muxingTasks.first().name
        activeTasks.size == 1 -> activeTasks.first().name
        activeTasks.size > 1 ->
          "${Formatters.formatBytes(downloadedBytes)} / ${Formatters.formatBytes(totalBytes)}"
        pausedTasks.isNotEmpty() -> "${pausedTasks.size} paused"
        else -> getString(R.string.app_name)
      }

    val subtitle =
      if (etaSeconds > 0L) {
        getString(
          R.string.notif_downloading_subtitle_eta,
          baseSubtitle,
          Formatters.formatDuration(etaSeconds),
        )
      } else {
        baseSubtitle
      }

    val builder =
      NotificationCompat.Builder(this, CHANNEL_ID)
        .setSmallIcon(android.R.drawable.stat_sys_download)
        .setContentTitle(title)
        .setContentText(subtitle)
        .setContentIntent(contentPendingIntent)
        .setOnlyAlertOnce(true)
        .setOngoing(isDownloading)
        .setVisibility(NotificationCompat.VISIBILITY_PUBLIC)
        .setPriority(NotificationCompat.PRIORITY_LOW)
        .setCategory(NotificationCompat.CATEGORY_PROGRESS)
        .setForegroundServiceBehavior(NotificationCompat.FOREGROUND_SERVICE_IMMEDIATE)

    if (isDownloading) {
      if (totalBytes > 0L) {
        val pct = ((downloadedBytes * 100L) / totalBytes).toInt().coerceIn(0, 100)
        builder.setProgress(100, pct, false)
      } else {
        builder.setProgress(0, 0, true)
      }
      builder.addAction(
        android.R.drawable.ic_media_pause,
        getString(R.string.notif_pause_all),
        pauseAllPendingIntent,
      )
    } else if (pausedTasks.isNotEmpty()) {
      builder.addAction(
        android.R.drawable.ic_media_play,
        getString(R.string.notif_resume_all),
        resumeAllPendingIntent,
      )
    }

    return builder.build()
  }

  private fun actionPendingIntent(action: String, requestCode: Int): PendingIntent {
    val intent = Intent(this, DownloadForegroundService::class.java).setAction(action)
    return PendingIntent.getService(
      this,
      requestCode,
      intent,
      PendingIntent.FLAG_UPDATE_CURRENT or PendingIntent.FLAG_IMMUTABLE,
    )
  }

  private fun ensureNotificationChannelOnce() {
    if (!channelRegistered.compareAndSet(false, true)) return
    val nm = getSystemService(NotificationManager::class.java) ?: return
    runCatching {
      val channel =
        NotificationChannel(
          CHANNEL_ID,
          getString(R.string.notif_channel_downloads),
          NotificationManager.IMPORTANCE_LOW,
        ).apply {
          description = getString(R.string.notif_channel_downloads_desc)
          lockscreenVisibility = Notification.VISIBILITY_PUBLIC
          setShowBadge(false)
        }
      nm.createNotificationChannel(channel)
    }.onFailure { err ->
      channelRegistered.set(false)
      Log.w(TAG, "createNotificationChannel failed: ${err.message}")
    }
  }

  companion object {
    private const val TAG = "DownloadFgService"
    const val CHANNEL_ID = "oneforall_downloads"
    private const val NOTIFICATION_ID = 4101
    private const val WAKE_LOCK_TAG = "OneForAll:ScreenOffDownloadWakeLock"
    private const val WIFI_LOCK_TAG = "OneForAll:ScreenOffDownloadWifiLock"
    // Rolling 12-minute cap renewed every 10 minutes while active downloads run
    private const val WAKE_LOCK_TIMEOUT_MS = 12L * 60L * 1000L
    private const val WAKE_LOCK_REFRESH_INTERVAL_MS = 10L * 60L * 1000L
    private const val NETWORK_NOTIFY_DEBOUNCE_MS = 1500L
    private const val MONITOR_POLL_INTERVAL_MS = 500L
    // 5-second grace window before releasing WakeLock/WifiLock or exiting foreground dataSync
    private const val LOCK_RELEASE_DEBOUNCE_MS = 5_000L
    private const val NOTIFICATION_THROTTLE_MS = 750L
    private const val IDLE_SHUTDOWN_TICKS = 4
    private val ACTIVE_TASK_STATUSES =
      setOf(
        "queued",
        "probing",
        "resolving",
        "downloading",
        "retrying",
        "waiting_for_tor",
        "waitingfortor",
        "verifying",
        "muxing",
        "muxing_ready",
      )
    private val IN_FLIGHT_SEGMENT_STATUSES = setOf("active", "connecting", "retrying", "stolen")

    private const val ACTION_SYNC = "com.oneforall.oneforall.action.SYNC"
    private const val ACTION_PAUSE_ALL = "com.oneforall.oneforall.action.PAUSE_ALL"
    private const val ACTION_RESUME_ALL = "com.oneforall.oneforall.action.RESUME_ALL"
    private const val ACTION_STOP = "com.oneforall.oneforall.action.STOP"

    // In-process running guard (never calls deprecated ActivityManager.getRunningServices)
    private val isServiceRunning = AtomicBoolean(false)
    private val channelRegistered = AtomicBoolean(false)

    @Volatile private var activeInstance: DownloadForegroundService? = null

    fun startOrSync(context: Context) {
      if (isServiceRunning.compareAndSet(false, true)) {
        val appCtx = context.applicationContext
        val intent = Intent(appCtx, DownloadForegroundService::class.java).setAction(ACTION_SYNC)
        runCatching {
          ContextCompat.startForegroundService(appCtx, intent)
          Log.i(TAG, "Requested startForegroundService for active download")
        }.onFailure { err ->
          isServiceRunning.set(false)
          Log.w(TAG, "startForegroundService failed: ${err.message}")
        }
      } else {
        // Service is already running (or starting): re-arm locks & monitor if already instantiated
        activeInstance?.onSyncRequested()
      }
    }

    fun stop(context: Context) {
      if (!isServiceRunning.get()) return
      val appCtx = context.applicationContext
      val intent = Intent(appCtx, DownloadForegroundService::class.java).setAction(ACTION_STOP)
      runCatching { appCtx.startService(intent) }
        .onFailure { err -> Log.w(TAG, "stop service intent failed: ${err.message}") }
    }
  }
}

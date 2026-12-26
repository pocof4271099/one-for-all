package com.oneforall.oneforall.ui

import android.Manifest
import android.content.Intent
import android.content.pm.PackageManager
import android.os.Build
import android.os.Bundle
import android.os.Looper
import android.os.MessageQueue
import androidx.activity.ComponentActivity
import androidx.activity.compose.ReportDrawnWhen
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import androidx.activity.result.contract.ActivityResultContracts
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.windowsizeclass.ExperimentalMaterial3WindowSizeClassApi
import androidx.compose.material3.windowsizeclass.calculateWindowSizeClass
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.runtime.withFrameNanos
import androidx.compose.ui.Modifier
import androidx.core.content.ContextCompat
import androidx.core.splashscreen.SplashScreen.Companion.installSplashScreen
import androidx.lifecycle.compose.collectAsStateWithLifecycle
import androidx.lifecycle.lifecycleScope
import androidx.lifecycle.viewmodel.compose.viewModel
import com.oneforall.oneforall.OneForAllApp
import com.oneforall.oneforall.ui.theme.OneForAllTheme
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext

/**
 * Thin Android Activity host for One for all.
 *
 * Cold-start & 120 FPS main-thread invariants:
 * - Edge-to-edge enabled with Android 17 adaptive large-screen WindowSizeClass support.
 * - Zero orientation locks; zero cold-start `BrowserTabManager`, `WebView`, or `CookieManager`
 *   initialization until the user explicitly opens the Browser tab.
 * - Frame 0 paints ONLY a lightweight themed surface so Choreographer draws the first window
 *   frame in < 16ms with zero skipped frames before mounting [AppScaffold] on Frame 1.
 * - Native `.so` loading, Rust SQLite WAL + Tokio + QUIC initialization, `YoutubeDL.init`, and
 *   snapshot polling are dispatched strictly off the main thread on [Dispatchers.IO] inside
 *   `LaunchedEffect(Unit)` after initial composition settles.
 */
class MainActivity : ComponentActivity() {
  private var attachedViewModel: OneForAllViewModel? = null
  private var incomingLink by mutableStateOf<String?>(null)

  override fun onNewIntent(intent: Intent) {
    super.onNewIntent(intent)
    setIntent(intent)
    intent.downloadLink()?.let { incomingLink = it }
  }

  @OptIn(ExperimentalMaterial3WindowSizeClassApi::class)
  override fun onCreate(savedInstanceState: Bundle?) {
    installSplashScreen()
    super.onCreate(savedInstanceState)
    enableEdgeToEdge()
    if (savedInstanceState == null) incomingLink = intent?.downloadLink()

    setContent {
      val windowSizeClass = calculateWindowSizeClass(this)
      var shellReady by remember { mutableStateOf(false) }

      // Keep Frame 0 ultra-minimal (< 16ms) so ART class loading and DownloadsScreen composition
      // never stall Choreographer on cold start.
      LaunchedEffect(Unit) {
        withFrameNanos { }
        shellReady = true
      }

      OneForAllTheme {
        if (!shellReady) {
          Surface(
            modifier = Modifier.fillMaxSize(),
            color = MaterialTheme.colorScheme.background,
          ) {}
        } else {
          val viewModel: OneForAllViewModel = viewModel()
          attachedViewModel = viewModel

          LaunchedEffect(viewModel) {
            withFrameNanos { }
            delay(FIRST_FRAME_SETTLE_MS)
            val app = application as? OneForAllApp
            Looper.myQueue().addIdleHandler(
              object : MessageQueue.IdleHandler {
                override fun queueIdle(): Boolean {
                  app?.prewarmWebViewAsync()
                  return false
                }
              }
            )
            withContext(Dispatchers.IO) {
              viewModel.startEngineAfterFirstFrame()
            }
          }

          // Isolated composable scope so 250ms download ticks never recompose MainActivity/Theme
          ReportStartupDrawn(viewModel = viewModel)

          val notificationPermissionLauncher =
            rememberLauncherForActivityResult(ActivityResultContracts.RequestPermission()) { _ -> }

          val requestNotificationsIfNeeded =
            remember(this, notificationPermissionLauncher) {
              {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                  val granted =
                    ContextCompat.checkSelfPermission(this, Manifest.permission.POST_NOTIFICATIONS) ==
                      PackageManager.PERMISSION_GRANTED
                  if (!granted) {
                    notificationPermissionLauncher.launch(Manifest.permission.POST_NOTIFICATIONS)
                  }
                }
              }
            }

          val localNetworkLauncher =
            rememberLauncherForActivityResult(ActivityResultContracts.RequestPermission()) { granted ->
              // The first probe ran without access, so repeat it once access is granted.
              val pending = viewModel.urlProbeState.value.url
              if (granted && pending.isNotBlank()) {
                viewModel.probeDownloadUrl(url = pending, immediate = true)
              }
            }

          AppScaffold(
            incomingLink = incomingLink,
            onIncomingLinkConsumed = { incomingLink = null },
            onLocalNetworkUrl = { url ->
              if (
                Build.VERSION.SDK_INT >= 37 &&
                  isLocalNetworkUrl(url) &&
                  checkSelfPermission(Manifest.permission.ACCESS_LOCAL_NETWORK) !=
                    PackageManager.PERMISSION_GRANTED
              ) {
                localNetworkLauncher.launch(Manifest.permission.ACCESS_LOCAL_NETWORK)
              }
            },
            viewModel = viewModel,
            widthSizeClass = windowSizeClass.widthSizeClass,
            onRequestNotificationPermission = requestNotificationsIfNeeded,
          )
        }
      }
    }
  }

  override fun onWindowFocusChanged(hasFocus: Boolean) {
    super.onWindowFocusChanged(hasFocus)
    if (hasFocus) {
      attachedViewModel?.refreshClipboardCacheAsync()
    }
  }

  override fun onPause() {
    // Strictly non-blocking: zero JNI, disk, SQLite, SharedPreferences, or WebView flush on main thread.
    val vm = attachedViewModel
    super.onPause()
    if (vm != null && !isDestroyed) {
      lifecycleScope.launch(Dispatchers.IO) {
        vm.onActivityPaused()
      }
    }
  }

  override fun onStop() {
    // Strictly non-blocking: dispatch deferred background pause + async cookie flush on Dispatchers.IO
    // (avoiding main-thread decorView.post stalls during visibilityChanged oldVisibility=true -> false).
    val vm = attachedViewModel
    super.onStop()
    if (vm != null && !isDestroyed) {
      lifecycleScope.launch(Dispatchers.IO) {
        vm.onActivityBackgrounded()
      }
    }
  }

  override fun onDestroy() {
    attachedViewModel = null
    super.onDestroy()
  }

  companion object {
    private const val FIRST_FRAME_SETTLE_MS = 120L
  }
}

@Composable
private fun ReportStartupDrawn(viewModel: OneForAllViewModel) {
  val uiState by viewModel.uiState.collectAsStateWithLifecycle()
  ReportDrawnWhen { uiState.isInitialized }
}

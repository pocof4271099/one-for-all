package com.oneforall.oneforall.ui.browser

import androidx.activity.compose.BackHandler
import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.FastOutSlowInEasing
import androidx.compose.animation.core.tween
import androidx.compose.animation.fadeIn
import androidx.compose.animation.fadeOut
import androidx.compose.animation.slideInVertically
import androidx.compose.animation.slideOutVertically
import androidx.compose.foundation.BorderStroke
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.horizontalScroll
import androidx.compose.foundation.interaction.MutableInteractionSource
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.imePadding
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.statusBarsPadding
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.filled.Audiotrack
import androidx.compose.material.icons.filled.Download
import androidx.compose.material.icons.filled.Movie
import androidx.compose.material.icons.filled.Refresh
import androidx.compose.material3.Button
import androidx.compose.material3.Card
import androidx.compose.material3.CardDefaults
import androidx.compose.material3.ExperimentalMaterial3ExpressiveApi
import androidx.compose.material3.FilterChip
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.LinearWavyProgressIndicator
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.Immutable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.testTag
import androidx.compose.ui.res.stringResource
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.zIndex
import com.oneforall.oneforall.R
import com.oneforall.oneforall.nativebridge.MediaFetchResultDto
import com.oneforall.oneforall.nativebridge.MediaStreamFormatDto
import com.oneforall.oneforall.nativebridge.UrlProbeResultDto
import com.oneforall.oneforall.ui.Formatters
import java.util.Locale
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch

private val CONTROL_AND_WHITESPACE_REGEX = Regex("""[\u0000-\u001F\u007F\s]+""")

private enum class MediaFilterTab(val label: String) {
  ALL("All"),
  MP4("MP4"),
  WEBM("WebM"),
  AUDIO("Audio"),
}

@Immutable
data class MediaFetcherSheetState(
  val mediaResult: MediaFetchResultDto? = null,
  val isLoading: Boolean = false,
  val isYouTubePage: Boolean = false,
  val errorMessage: String? = null,
  val directFileProbe: UrlProbeResultDto? = null,
  val fallbackDirectUrl: String = "",
  val prioritizeDirectProbe: Boolean = false,
)

@Immutable
data class MediaFetcherSheetActions(
  val onDismiss: () -> Unit,
  val onRefresh: () -> Unit,
  val onDownloadFormat: (
    suggestedFilename: String,
    originalExt: String?,
    format: MediaStreamFormatDto,
  ) -> Unit,
  val onFormatSelected: (MediaStreamFormatDto) -> Unit = {},
  val onDownloadDirectFile: ((UrlProbeResultDto, String) -> Unit)? = null,
  val onDownloadDirectly: ((String) -> Unit)? = null,
)

fun resolveLockedExtensionForFormat(format: MediaStreamFormatDto): String =
  Formatters.resolveFormatDotExtension(format)

/**
 * Builds the default editable media base name without duplicating Rust's OS-safe character
 * sanitization or 140-char smart truncation.
 */
fun buildDefaultMediaBaseName(title: String, format: MediaStreamFormatDto?): String {
  val cleanBase =
    title
      .replace(CONTROL_AND_WHITESPACE_REGEX, " ")
      .trim()
      .trim('.')
      .trim()
      .ifBlank { "media" }
  val qualityTag = Formatters.buildQualityFilenameTag(format)
  return if (qualityTag.isNotEmpty() && !cleanBase.endsWith("_$qualityTag", ignoreCase = true)) {
    "${cleanBase}_$qualityTag"
  } else {
    cleanBase
  }
}

private fun formatSelectionKey(format: MediaStreamFormatDto): String =
  "${format.videoFormatId.orEmpty()}|${format.audioFormatId.orEmpty()}|${format.itag}|${format.qualityLabel}|${format.container}|${format.codec.orEmpty()}"

private fun findBestMatchingFormat(
  allFormats: List<MediaStreamFormatDto>,
  previousKey: String?,
): MediaStreamFormatDto? {
  if (allFormats.isEmpty()) return null
  if (previousKey.isNullOrBlank()) return allFormats.firstOrNull()
  allFormats.firstOrNull { formatSelectionKey(it) == previousKey }?.let { return it }
  val parts = previousKey.split('|')
  val prevVideoId = parts.getOrNull(0).orEmpty()
  val prevAudioId = parts.getOrNull(1).orEmpty()
  val prevItag = parts.getOrNull(2)?.toIntOrNull() ?: 0
  val prevLabel = parts.getOrNull(3).orEmpty()
  val prevContainer = parts.getOrNull(4).orEmpty()
  if (prevItag > 0) {
    allFormats.firstOrNull { it.itag == prevItag }?.let { return it }
  }
  if (prevVideoId.isNotEmpty() || prevAudioId.isNotEmpty()) {
    allFormats.firstOrNull {
      it.videoFormatId.orEmpty() == prevVideoId && it.audioFormatId.orEmpty() == prevAudioId
    }?.let { return it }
  }
  if (prevLabel.isNotEmpty()) {
    allFormats.firstOrNull {
      it.qualityLabel == prevLabel && it.container == prevContainer
    }?.let { return it }
    allFormats.firstOrNull { it.qualityLabel == prevLabel }?.let { return it }
  }
  return allFormats.firstOrNull()
}

/**
 * Pure in-window Material 3 Expressive bottom sheet displaying resolved Video/Audio qualities and
 * direct file downloads. Eliminates `android.app.Dialog` / `ViewRootImpl` creation overhead for
 * instant 120 FPS opening with zero shader misses.
 */
@Composable
fun MediaFetcherBottomSheet(
  state: MediaFetcherSheetState,
  actions: MediaFetcherSheetActions,
) {
  val coroutineScope = rememberCoroutineScope()
  var sheetVisible by remember { mutableStateOf(false) }
  var isDismissing by remember { mutableStateOf(false) }

  LaunchedEffect(Unit) { sheetVisible = true }

  val dismissWithAnimation: () -> Unit = {
    if (!isDismissing) {
      isDismissing = true
      sheetVisible = false
      coroutineScope.launch {
        delay(170L)
        actions.onDismiss()
      }
    }
  }

  BackHandler(enabled = sheetVisible && !isDismissing) {
    dismissWithAnimation()
  }

  Box(
    modifier =
      Modifier.fillMaxSize()
        .zIndex(3f)
        .testTag("media_fetcher_bottom_sheet"),
    contentAlignment = Alignment.BottomCenter,
  ) {
    AnimatedVisibility(
      visible = sheetVisible,
      enter = fadeIn(animationSpec = tween(160, easing = FastOutSlowInEasing)),
      exit = fadeOut(animationSpec = tween(150, easing = FastOutSlowInEasing)),
    ) {
      Box(
        modifier =
          Modifier.fillMaxSize()
            .background(Color.Black.copy(alpha = 0.44f))
            .clickable(
              interactionSource = remember { MutableInteractionSource() },
              indication = null,
              onClick = dismissWithAnimation,
            ),
      )
    }

    AnimatedVisibility(
      visible = sheetVisible,
      enter =
        slideInVertically(
          animationSpec = tween(180, easing = FastOutSlowInEasing),
          initialOffsetY = { it / 2 },
        ) + fadeIn(animationSpec = tween(140, easing = FastOutSlowInEasing)),
      exit =
        slideOutVertically(
          animationSpec = tween(160, easing = FastOutSlowInEasing),
          targetOffsetY = { it },
        ) + fadeOut(animationSpec = tween(130, easing = FastOutSlowInEasing)),
    ) {
      Surface(
        shape = RoundedCornerShape(topStart = 24.dp, topEnd = 24.dp),
        color = MaterialTheme.colorScheme.surfaceContainerLow,
        tonalElevation = 0.dp,
        shadowElevation = 0.dp,
        border = BorderStroke(1.dp, MaterialTheme.colorScheme.outlineVariant),
        modifier =
          Modifier.fillMaxWidth()
            .widthIn(max = 640.dp)
            .statusBarsPadding()
            .imePadding()
            .navigationBarsPadding()
            .clickable(
              interactionSource = remember { MutableInteractionSource() },
              indication = null,
              onClick = {},
            ),
      ) {
        Column(modifier = Modifier.fillMaxWidth()) {
          Box(
            modifier =
              Modifier.align(Alignment.CenterHorizontally)
                .padding(top = 10.dp, bottom = 6.dp)
                .width(36.dp)
                .height(4.dp)
                .clip(RoundedCornerShape(2.dp))
                .background(MaterialTheme.colorScheme.onSurfaceVariant.copy(alpha = 0.35f)),
          )
          MediaFetcherSheetContent(state = state, actions = actions)
        }
      }
    }
  }
}

@Composable
private fun MediaFetcherSheetContent(
  state: MediaFetcherSheetState,
  actions: MediaFetcherSheetActions,
) {
  val mediaResult = state.mediaResult
  val videoFormats =
    remember(mediaResult) {
      if (mediaResult == null) emptyList()
      else {
        (mediaResult.adaptiveVideoStreams + mediaResult.progressiveStreams)
          .distinctBy(::formatSelectionKey)
          .sortedWith(
            compareByDescending<MediaStreamFormatDto> { it.height ?: 0 }
              .thenByDescending { it.fps ?: 0 }
              .thenByDescending { it.bitrateBps }
          )
      }
    }
  val audioFormats =
    remember(mediaResult) {
      mediaResult?.adaptiveAudioStreams
        ?.distinctBy(::formatSelectionKey)
        ?.sortedByDescending { it.bitrateBps }
        .orEmpty()
    }
  val allFormats = remember(videoFormats, audioFormats) { videoFormats + audioFormats }
  val mediaTitle = mediaResult?.title?.takeIf { it.isNotBlank() } ?: "media"
  val sheetIdentityKey =
    mediaResult?.videoId?.trim()?.takeIf { it.isNotEmpty() }
      ?: mediaResult?.sourceUrl?.trim()?.takeIf { it.isNotEmpty() }
      ?: mediaTitle

  var activeFilter by remember(sheetIdentityKey) { mutableStateOf(MediaFilterTab.ALL) }
  val hasMp4 =
    remember(videoFormats) {
      videoFormats.any { Formatters.resolveFormatDotExtension(it).equals(".mp4", true) }
    }
  val hasWebm =
    remember(videoFormats) {
      videoFormats.any { Formatters.resolveFormatDotExtension(it).equals(".webm", true) }
    }
  val visibleTabs =
    remember(hasMp4, hasWebm, audioFormats.isNotEmpty()) {
      buildList {
        add(MediaFilterTab.ALL)
        if (hasMp4) add(MediaFilterTab.MP4)
        if (hasWebm) add(MediaFilterTab.WEBM)
        if (audioFormats.isNotEmpty()) add(MediaFilterTab.AUDIO)
      }
    }
  val filteredVideoFormats =
    remember(videoFormats, activeFilter) {
      when (activeFilter) {
        MediaFilterTab.ALL -> videoFormats
        MediaFilterTab.MP4 ->
          videoFormats.filter { Formatters.resolveFormatDotExtension(it).equals(".mp4", true) }
        MediaFilterTab.WEBM ->
          videoFormats.filter { Formatters.resolveFormatDotExtension(it).equals(".webm", true) }
        MediaFilterTab.AUDIO -> emptyList()
      }
    }
  val filteredAudioFormats =
    remember(audioFormats, activeFilter) {
      when (activeFilter) {
        MediaFilterTab.ALL,
        MediaFilterTab.AUDIO -> audioFormats
        MediaFilterTab.MP4,
        MediaFilterTab.WEBM -> emptyList()
      }
    }

  var selectedFormatKey by remember(sheetIdentityKey) {
    mutableStateOf(allFormats.firstOrNull()?.let(::formatSelectionKey))
  }
  val selectedFormat =
    remember(allFormats, selectedFormatKey) {
      findBestMatchingFormat(allFormats, selectedFormatKey)
    }

  var userEditedName by remember(sheetIdentityKey) { mutableStateOf(false) }
  var editableBaseName by remember(sheetIdentityKey) {
    mutableStateOf(buildDefaultMediaBaseName(mediaTitle, allFormats.firstOrNull()))
  }

  LaunchedEffect(allFormats) {
    val matchedKey = findBestMatchingFormat(allFormats, selectedFormatKey)?.let(::formatSelectionKey)
    if (matchedKey != null && matchedKey != selectedFormatKey) {
      selectedFormatKey = matchedKey
    }
  }
  LaunchedEffect(selectedFormat, mediaTitle, userEditedName) {
    val fmt = selectedFormat ?: return@LaunchedEffect
    if (!userEditedName) {
      editableBaseName = buildDefaultMediaBaseName(mediaTitle, fmt)
    }
  }

  val directProbe = state.directFileProbe
  var directFileBaseName by remember(directProbe?.resolvedUrl, directProbe?.filename) {
    mutableStateOf(
      directProbe?.baseName?.takeIf { it.isNotBlank() }
        ?: directProbe?.filename?.let { Formatters.splitFilenameAndExtension(it).first }.orEmpty()
          .ifBlank { "download" }
    )
  }

  val lockedExt =
    remember(selectedFormat) {
      selectedFormat?.let(::resolveLockedExtensionForFormat) ?: ".mp4"
    }

  val headerTitle =
    mediaResult?.title?.takeIf { it.isNotBlank() } ?: stringResource(R.string.media_fetcher_title)
  val headerMeta =
    remember(mediaResult?.extractor, mediaResult?.durationSecs) {
      if (mediaResult == null) ""
      else {
        buildString {
          if (mediaResult.extractor.isNotBlank()) append(mediaResult.extractor.uppercase(Locale.US))
          if (mediaResult.durationSecs > 0L) {
            if (isNotEmpty()) append(" • ")
            append(Formatters.formatDuration(mediaResult.durationSecs))
          }
        }
      }
    }

  var downloadDispatched by remember(sheetIdentityKey) { mutableStateOf(false) }
  var directDispatched by remember(directProbe?.resolvedUrl, directProbe?.filename) {
    mutableStateOf(false)
  }

  val dispatchFormatDownload: (MediaStreamFormatDto) -> Unit = { format ->
    if (!downloadDispatched) {
      downloadDispatched = true
      val fmtExt = resolveLockedExtensionForFormat(format)
      val cleanBase =
        if (userEditedName) {
          editableBaseName.trim().ifEmpty { buildDefaultMediaBaseName(mediaTitle, format) }
        } else {
          buildDefaultMediaBaseName(mediaTitle, format)
        }
      val finalName = Formatters.combineFilenameWithLockedExtension(cleanBase, fmtExt)
      actions.onDismiss()
      actions.onDownloadFormat(finalName, fmtExt.trimStart('.'), format)
    }
  }

  Column(modifier = Modifier.fillMaxWidth().padding(horizontal = 14.dp)) {
    MediaSheetHeader(
      title = headerTitle,
      metaText = headerMeta,
      onRefresh = actions.onRefresh,
    )

    Spacer(modifier = Modifier.height(8.dp))

    if (state.isLoading) {
      MediaSheetLoadingBanner(isYouTubePage = state.isYouTubePage)
    }

    val validDirectProbe =
      directProbe?.takeIf {
        it.ok && !it.isMediaPage && (state.prioritizeDirectProbe || allFormats.isEmpty())
      }
    val onDownloadDirect = actions.onDownloadDirectFile
    when {
      !state.isLoading && allFormats.isEmpty() && validDirectProbe == null -> {
        val displayError =
          state.errorMessage?.trim()?.takeIf { it.isNotEmpty() }
            ?: mediaResult?.error?.trim()?.takeIf { it.isNotEmpty() }
            ?: stringResource(R.string.media_fetcher_empty)
        MediaSheetEmptyError(
          displayError = displayError,
          onRefresh = actions.onRefresh,
          onDownloadDirectly =
            if (state.fallbackDirectUrl.isNotBlank() && actions.onDownloadDirectly != null) {
              {
                actions.onDismiss()
                actions.onDownloadDirectly(state.fallbackDirectUrl)
              }
            } else {
              null
            },
        )
      }

      validDirectProbe != null && onDownloadDirect != null -> {
        MediaDirectFileSection(
          probe = validDirectProbe,
          baseName = directFileBaseName,
          onBaseNameChange = { directFileBaseName = it },
          onDownload = { finalName ->
            if (!directDispatched) {
              directDispatched = true
              actions.onDismiss()
              onDownloadDirect(validDirectProbe, finalName)
            }
          },
        )
      }

      allFormats.isNotEmpty() -> {
        MediaFilenameEditorCard(
          baseName = editableBaseName,
          lockedExt = lockedExt,
          onBaseNameChange = {
            editableBaseName = it
            userEditedName = true
          },
        )
        Spacer(modifier = Modifier.height(8.dp))
        if (visibleTabs.size > 1) {
          MediaFormatFilterChips(
            visibleTabs = visibleTabs,
            activeFilter = activeFilter,
            onSelectFilter = { activeFilter = it },
          )
        }
        MediaFormatsLazyList(
          filteredVideoFormats = filteredVideoFormats,
          filteredAudioFormats = filteredAudioFormats,
          selectedFormatKey = selectedFormat?.let(::formatSelectionKey),
          onSelectFormat = { fmt, key ->
            selectedFormatKey = key
            actions.onFormatSelected(fmt)
            dispatchFormatDownload(fmt)
          },
          onQuickDownload = { fmt ->
            actions.onFormatSelected(fmt)
            dispatchFormatDownload(fmt)
          },
        )
        if (selectedFormat != null) {
          MediaDownloadActionBar(
            selectedFormat = selectedFormat,
            lockedExt = lockedExt,
            onClick = { dispatchFormatDownload(selectedFormat) },
          )
        }
      }
    }
  }
}

@Composable
private fun MediaSheetHeader(
  title: String,
  metaText: String,
  onRefresh: () -> Unit,
) {
  Row(
    modifier = Modifier.fillMaxWidth(),
    verticalAlignment = Alignment.CenterVertically,
  ) {
    Column(modifier = Modifier.weight(1f)) {
      Text(
        text = title,
        style = MaterialTheme.typography.titleMedium,
        fontWeight = FontWeight.Bold,
        maxLines = 2,
        overflow = TextOverflow.Ellipsis,
      )
      if (metaText.isNotEmpty()) {
        Text(
          text = metaText,
          style = MaterialTheme.typography.labelSmall,
          color = MaterialTheme.colorScheme.onSurfaceVariant,
        )
      }
    }
    IconButton(
      onClick = onRefresh,
      modifier = Modifier.testTag("media_fetcher_refresh_button"),
    ) {
      Icon(
        imageVector = Icons.Filled.Refresh,
        contentDescription = stringResource(R.string.media_fetcher_refresh),
      )
    }
  }
}

@OptIn(ExperimentalMaterial3ExpressiveApi::class)
@Composable
private fun MediaSheetLoadingBanner(isYouTubePage: Boolean) {
  Column(modifier = Modifier.fillMaxWidth()) {
    LinearWavyProgressIndicator(modifier = Modifier.fillMaxWidth())
    Spacer(modifier = Modifier.height(6.dp))
    Text(
      text =
        stringResource(
          if (isYouTubePage) R.string.media_fetcher_fetching_youtube
          else R.string.media_fetcher_loading
        ),
      style = MaterialTheme.typography.bodySmall,
      color = MaterialTheme.colorScheme.onSurfaceVariant,
      modifier = Modifier.testTag("media_fetcher_loading_status"),
    )
    Spacer(modifier = Modifier.height(16.dp))
  }
}

@Composable
private fun MediaSheetEmptyError(
  displayError: String,
  onRefresh: () -> Unit,
  onDownloadDirectly: (() -> Unit)? = null,
) {
  Column(
    modifier = Modifier.fillMaxWidth().padding(top = 8.dp, bottom = 24.dp),
    verticalArrangement = Arrangement.spacedBy(10.dp),
  ) {
    Surface(
      shape = MaterialTheme.shapes.small,
      color = MaterialTheme.colorScheme.surfaceContainerHigh,
      modifier = Modifier.fillMaxWidth().testTag("media_fetcher_error_card"),
    ) {
      Text(
        text = displayError,
        style = MaterialTheme.typography.bodyMedium,
        color = MaterialTheme.colorScheme.onSurfaceVariant,
        modifier = Modifier.padding(horizontal = 12.dp, vertical = 10.dp),
      )
    }
    if (onDownloadDirectly != null) {
      Button(
        onClick = onDownloadDirectly,
        modifier =
          Modifier.fillMaxWidth()
            .heightIn(min = 48.dp)
            .testTag("media_fetcher_download_directly_button"),
      ) {
        Icon(
          imageVector = Icons.Filled.Download,
          contentDescription = null,
          modifier = Modifier.size(18.dp),
        )
        Spacer(modifier = Modifier.width(8.dp))
        Text(stringResource(R.string.action_download_directly))
      }
    }
    Button(
      onClick = onRefresh,
      modifier =
        Modifier.fillMaxWidth()
          .heightIn(min = 48.dp)
          .testTag("media_fetcher_retry_button"),
    ) {
      Icon(
        imageVector = Icons.Filled.Refresh,
        contentDescription = null,
        modifier = Modifier.size(18.dp),
      )
      Spacer(modifier = Modifier.width(8.dp))
      Text(stringResource(R.string.action_retry))
    }
  }
}

@Composable
private fun MediaDirectFileSection(
  probe: UrlProbeResultDto,
  baseName: String,
  onBaseNameChange: (String) -> Unit,
  onDownload: (String) -> Unit,
) {
  val directExt =
    Formatters.normalizeDotExtension(probe.extension)
      ?: Formatters.normalizeDotExtension(Formatters.splitFilenameAndExtension(probe.filename).second)
      ?: ""
  val directSizeText =
    if (probe.totalBytes > 0L) Formatters.formatMegabytesOrGigabytes(probe.totalBytes) else null

  Column(modifier = Modifier.fillMaxWidth()) {
    OutlinedTextField(
      value = baseName,
      onValueChange = onBaseNameChange,
      label = { Text(stringResource(R.string.field_filename_label)) },
      singleLine = true,
      trailingIcon =
        if (directExt.isNotEmpty()) {
          {
            MediaCompactBadge(
              text = directExt,
              containerColor = MaterialTheme.colorScheme.tertiaryContainer,
              contentColor = MaterialTheme.colorScheme.onTertiaryContainer,
              monospace = false,
              modifier = Modifier.padding(end = 8.dp).testTag("media_fetcher_direct_locked_ext_pill"),
            )
          }
        } else {
          null
        },
      modifier = Modifier.fillMaxWidth().testTag("media_fetcher_direct_filename_input"),
    )
    Spacer(modifier = Modifier.height(8.dp))
    Row(
      verticalAlignment = Alignment.CenterVertically,
      horizontalArrangement = Arrangement.spacedBy(8.dp),
    ) {
      if (directExt.isNotEmpty()) {
        MediaCompactBadge(
          text = directExt,
          containerColor = MaterialTheme.colorScheme.tertiaryContainer,
          contentColor = MaterialTheme.colorScheme.onTertiaryContainer,
          monospace = false,
        )
      }
      if (directSizeText != null) {
        MediaCompactBadge(
          text = directSizeText,
          containerColor = MaterialTheme.colorScheme.secondaryContainer,
          contentColor = MaterialTheme.colorScheme.onSecondaryContainer,
          monospace = false,
        )
      }
    }
    Spacer(modifier = Modifier.height(14.dp))
    Button(
      onClick = {
        val finalName =
          Formatters.combineFilenameWithLockedExtension(
            baseName.trim().ifEmpty { probe.baseName.ifBlank { "download" } },
            directExt,
          )
        onDownload(finalName)
      },
      modifier =
        Modifier.fillMaxWidth()
          .padding(bottom = 24.dp)
          .heightIn(min = 48.dp)
          .testTag("media_fetcher_download_direct_button"),
    ) {
      Icon(
        imageVector = Icons.Filled.Download,
        contentDescription = null,
        modifier = Modifier.size(18.dp),
      )
      Spacer(modifier = Modifier.width(8.dp))
      Text(
        text =
          buildString {
            append(stringResource(R.string.action_download))
            if (directExt.isNotEmpty()) append(" $directExt")
            if (directSizeText != null) append(" · $directSizeText")
          },
        maxLines = 1,
        overflow = TextOverflow.Ellipsis,
      )
    }
  }
}

@Composable
private fun MediaFilenameEditorCard(
  baseName: String,
  lockedExt: String,
  onBaseNameChange: (String) -> Unit,
) {
  OutlinedTextField(
    value = baseName,
    onValueChange = onBaseNameChange,
    label = { Text(stringResource(R.string.field_filename_label)) },
    singleLine = true,
    trailingIcon = {
      MediaCompactBadge(
        text = lockedExt,
        containerColor = MaterialTheme.colorScheme.tertiaryContainer,
        contentColor = MaterialTheme.colorScheme.onTertiaryContainer,
        monospace = false,
        modifier = Modifier.padding(end = 8.dp).testTag("media_fetcher_locked_ext_pill"),
      )
    },
    modifier = Modifier.fillMaxWidth().testTag("media_fetcher_filename_input"),
  )
}

@Composable
private fun MediaFormatFilterChips(
  visibleTabs: List<MediaFilterTab>,
  activeFilter: MediaFilterTab,
  onSelectFilter: (MediaFilterTab) -> Unit,
) {
  Row(
    horizontalArrangement = Arrangement.spacedBy(8.dp),
    modifier =
      Modifier.fillMaxWidth()
        .horizontalScroll(rememberScrollState())
        .padding(bottom = 6.dp)
        .testTag("media_fetcher_filter_chips"),
  ) {
    visibleTabs.forEach { tab ->
      FilterChip(
        selected = activeFilter == tab,
        onClick = { onSelectFilter(tab) },
        label = { Text(text = tab.label, maxLines = 1, softWrap = false) },
        modifier = Modifier.testTag("media_filter_${tab.name.lowercase(Locale.US)}"),
      )
    }
  }
}

@Composable
private fun MediaFormatsLazyList(
  filteredVideoFormats: List<MediaStreamFormatDto>,
  filteredAudioFormats: List<MediaStreamFormatDto>,
  selectedFormatKey: String?,
  onSelectFormat: (MediaStreamFormatDto, String) -> Unit,
  onQuickDownload: (MediaStreamFormatDto) -> Unit,
) {
  LazyColumn(
    contentPadding = PaddingValues(bottom = 12.dp),
    verticalArrangement = Arrangement.spacedBy(8.dp),
    modifier =
      Modifier.fillMaxWidth()
        .heightIn(max = 360.dp)
        .testTag("media_fetcher_formats_list"),
  ) {
    if (filteredVideoFormats.isNotEmpty()) {
      item(key = "hdr_video") {
        MediaSectionHeader(
          icon = Icons.Filled.Movie,
          tint = MaterialTheme.colorScheme.primary,
          title = "${stringResource(R.string.media_fetcher_video_section)} (${filteredVideoFormats.size})",
          modifier = Modifier.padding(top = 2.dp),
        )
      }
      items(
        items = filteredVideoFormats,
        key = { "v_${formatSelectionKey(it)}" },
      ) { fmt ->
        val key = formatSelectionKey(fmt)
        MediaFormatRowItem(
          format = fmt,
          isAudio = false,
          isSelected = key == selectedFormatKey,
          onSelect = { onSelectFormat(fmt, key) },
          onQuickDownload = { onQuickDownload(fmt) },
          modifier = Modifier.animateItem(),
        )
      }
    }
    if (filteredAudioFormats.isNotEmpty()) {
      item(key = "hdr_audio") {
        MediaSectionHeader(
          icon = Icons.Filled.Audiotrack,
          tint = MaterialTheme.colorScheme.secondary,
          title = "${stringResource(R.string.media_fetcher_audio_section)} (${filteredAudioFormats.size})",
          modifier = Modifier.padding(top = 8.dp),
        )
      }
      items(
        items = filteredAudioFormats,
        key = { "a_${formatSelectionKey(it)}" },
      ) { fmt ->
        val key = formatSelectionKey(fmt)
        MediaFormatRowItem(
          format = fmt,
          isAudio = true,
          isSelected = key == selectedFormatKey,
          onSelect = { onSelectFormat(fmt, key) },
          onQuickDownload = { onQuickDownload(fmt) },
          modifier = Modifier.animateItem(),
        )
      }
    }
  }
}

@Composable
private fun MediaSectionHeader(
  icon: androidx.compose.ui.graphics.vector.ImageVector,
  tint: Color,
  title: String,
  modifier: Modifier = Modifier,
) {
  Row(
    verticalAlignment = Alignment.CenterVertically,
    horizontalArrangement = Arrangement.spacedBy(6.dp),
    modifier = modifier,
  ) {
    Icon(
      imageVector = icon,
      contentDescription = null,
      tint = tint,
      modifier = Modifier.size(18.dp),
    )
    Text(
      text = title,
      style = MaterialTheme.typography.titleSmall,
      fontWeight = FontWeight.SemiBold,
    )
  }
}

@Composable
private fun MediaDownloadActionBar(
  selectedFormat: MediaStreamFormatDto,
  lockedExt: String,
  onClick: () -> Unit,
) {
  Spacer(modifier = Modifier.height(6.dp))
  Button(
    onClick = onClick,
    modifier =
      Modifier.fillMaxWidth()
        .padding(bottom = 24.dp)
        .heightIn(min = 48.dp)
        .testTag("media_fetcher_download_selected_button"),
  ) {
    Icon(
      imageVector = Icons.Filled.Download,
      contentDescription = null,
      modifier = Modifier.size(18.dp),
    )
    Spacer(modifier = Modifier.width(8.dp))
    Text(
      text =
        "${stringResource(R.string.action_download)} ${selectedFormat.qualityLabel.ifBlank { lockedExt.trimStart('.').uppercase(Locale.US) }}",
      maxLines = 1,
      overflow = TextOverflow.Ellipsis,
    )
  }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun MediaFormatRowItem(
  format: MediaStreamFormatDto,
  isAudio: Boolean,
  isSelected: Boolean,
  onSelect: () -> Unit,
  onQuickDownload: () -> Unit,
  modifier: Modifier = Modifier,
) {
  val totalBytes =
    when {
      !isAudio && format.pairedAudioBytes > 0L && format.contentLengthBytes > 0L ->
        format.contentLengthBytes + format.pairedAudioBytes
      format.totalBytes > 0L -> format.totalBytes
      else -> format.contentLengthBytes
    }
  val sizeText =
    when {
      totalBytes > 0L -> Formatters.formatMegabytesOrGigabytes(totalBytes)
      format.sizeMb > 0.0 -> String.format(Locale.US, "%.2f MB", format.sizeMb)
      else -> "Stream"
    }
  val dotExt = Formatters.resolveFormatDotExtension(format)
  val codecChip = Formatters.formatCodecDisplayBadge(format.codec, isAudio)
  val primaryLabel =
    format.qualityLabel.ifBlank {
      when {
        isAudio -> "Audio · ${dotExt.trimStart('.').uppercase(Locale.US)}"
        (format.height ?: 0) >= 2160 -> "2160p 4K"
        (format.height ?: 0) >= 1440 -> "1440p 2K"
        (format.height ?: 0) > 0 -> "${format.height}p"
        else -> "Video"
      }
    }
  val extraMeta =
    buildList {
      if (!isAudio && format.fps != null && format.fps > 30 && !primaryLabel.contains("${format.fps}")) {
        add("${format.fps}fps")
      }
      if (isAudio && format.bitrateBps > 0L) {
        add("${format.bitrateBps / 1000L} kbps")
      }
    }.joinToString(" • ")
  val isHlsFormat = format.isHls || format.protocol.equals("hls", ignoreCase = true)

  Card(
    shape = MaterialTheme.shapes.small,
    colors =
      CardDefaults.cardColors(
        containerColor =
          if (isSelected) MaterialTheme.colorScheme.primaryContainer
          else MaterialTheme.colorScheme.surfaceContainerLow,
      ),
    border = if (isSelected) BorderStroke(1.dp, MaterialTheme.colorScheme.primary) else null,
    modifier =
      modifier
        .fillMaxWidth()
        .testTag("media_format_${format.qualityLabel}_${format.container}_${format.codec.orEmpty()}")
        .clickable(onClick = onSelect),
  ) {
    Row(
      modifier =
        Modifier.fillMaxWidth()
          .heightIn(min = 54.dp)
          .padding(start = 12.dp, end = 4.dp, top = 7.dp, bottom = 7.dp),
      verticalAlignment = Alignment.CenterVertically,
    ) {
      Column(
        modifier = Modifier.weight(1f),
        verticalArrangement = Arrangement.spacedBy(4.dp),
      ) {
        Text(
          text = primaryLabel,
          style = MaterialTheme.typography.bodyMedium,
          fontWeight = FontWeight.SemiBold,
          maxLines = 1,
          overflow = TextOverflow.Ellipsis,
        )
        FlowRow(
          horizontalArrangement = Arrangement.spacedBy(5.dp),
          verticalArrangement = Arrangement.spacedBy(4.dp),
        ) {
          MediaCompactBadge(
            text = dotExt,
            containerColor = MaterialTheme.colorScheme.tertiaryContainer,
            contentColor = MaterialTheme.colorScheme.onTertiaryContainer,
            monospace = true,
          )
          if (codecChip != null) {
            MediaCompactBadge(
              text = codecChip,
              containerColor = MaterialTheme.colorScheme.secondaryContainer,
              contentColor = MaterialTheme.colorScheme.onSecondaryContainer,
              monospace = false,
            )
          }
          if (isHlsFormat) {
            MediaCompactBadge(
              text = "HLS",
              containerColor = MaterialTheme.colorScheme.secondaryContainer,
              contentColor = MaterialTheme.colorScheme.onSecondaryContainer,
              monospace = false,
            )
          } else if (format.needsFfmpegMux || !format.pairedAudioUrl.isNullOrBlank()) {
            MediaCompactBadge(
              text = stringResource(R.string.media_fetcher_mux_badge),
              containerColor = MaterialTheme.colorScheme.surfaceContainerHighest,
              contentColor = MaterialTheme.colorScheme.onSurfaceVariant,
              monospace = false,
            )
          }
          if (format.isCappedFallback) {
            MediaCompactBadge(
              text = stringResource(R.string.media_fetcher_capped_fallback_badge),
              containerColor = MaterialTheme.colorScheme.errorContainer,
              contentColor = MaterialTheme.colorScheme.onErrorContainer,
              monospace = false,
            )
          }
          if (extraMeta.isNotEmpty()) {
            Text(
              text = extraMeta,
              style = MaterialTheme.typography.labelSmall,
              color = MaterialTheme.colorScheme.onSurfaceVariant,
              modifier = Modifier.padding(top = 1.dp),
            )
          }
        }
      }
      Spacer(modifier = Modifier.width(6.dp))
      Text(
        text = sizeText,
        style = MaterialTheme.typography.labelLarge,
        fontWeight = FontWeight.SemiBold,
        color = MaterialTheme.colorScheme.primary,
      )
      Spacer(modifier = Modifier.width(2.dp))
      IconButton(
        onClick = onQuickDownload,
        modifier = Modifier.testTag("media_format_download_${format.qualityLabel}_${format.container}"),
      ) {
        Icon(
          imageVector = Icons.Filled.Download,
          contentDescription = stringResource(R.string.action_start_download),
          tint = MaterialTheme.colorScheme.primary,
          modifier = Modifier.size(20.dp),
        )
      }
    }
  }
}

@Composable
private fun MediaCompactBadge(
  text: String,
  containerColor: Color,
  contentColor: Color,
  monospace: Boolean,
  modifier: Modifier = Modifier,
) {
  Surface(
    shape = MaterialTheme.shapes.extraSmall,
    color = containerColor,
    modifier = modifier,
  ) {
    Text(
      text = text,
      style = MaterialTheme.typography.labelSmall,
      fontFamily = if (monospace) FontFamily.Monospace else null,
      fontWeight = FontWeight.Bold,
      color = contentColor,
      modifier = Modifier.padding(horizontal = 6.dp, vertical = 2.dp),
    )
  }
}

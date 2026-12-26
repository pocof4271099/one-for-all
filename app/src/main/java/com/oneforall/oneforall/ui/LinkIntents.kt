package com.oneforall.oneforall.ui

import android.content.Intent
import android.net.Uri

private val DOWNLOAD_LINK = Regex("""(?i)\b(?:https?://|ftp://|ed2k://|magnet:\?)\S+""")
private const val MAX_SHARED_TEXT = 8_192

/** Extracts a download link from a Share or VIEW intent. The user still confirms the download. */
internal fun Intent.downloadLink(): String? {
  if (flags and Intent.FLAG_ACTIVITY_LAUNCHED_FROM_HISTORY != 0) return null
  val text =
    when (action) {
      Intent.ACTION_SEND -> getCharSequenceExtra(Intent.EXTRA_TEXT)?.toString()
      Intent.ACTION_VIEW -> dataString?.takeIf { it.startsWith("ed2k:", ignoreCase = true) }
      else -> null
    } ?: return null
  return DOWNLOAD_LINK.find(text.take(MAX_SHARED_TEXT))?.value
}

/** True for literal private or link-local addresses, `.local` names and single-label hosts. */
internal fun isLocalNetworkUrl(url: String): Boolean {
  val uri = Uri.parse(url.trim())
  if (uri.scheme?.lowercase() !in setOf("http", "https", "ftp")) return false
  val host = uri.host?.lowercase()?.trim('[', ']') ?: return false
  if (host == "localhost" || host == "::1" || host.startsWith("127.")) return false
  if (':' in host) return host.startsWith("fe80:") || host.startsWith("fc") || host.startsWith("fd")
  val parts = host.split('.')
  val octets = parts.mapNotNull { it.toIntOrNull() }
  if (parts.size == 4 && octets.size == 4) {
    val (a, b) = octets
    return a == 10 || (a == 172 && b in 16..31) || (a == 192 && b == 168) || (a == 169 && b == 254)
  }
  return host.endsWith(".local") || '.' !in host
}

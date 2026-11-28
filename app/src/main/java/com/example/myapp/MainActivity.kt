package com.example.myapp

import android.accessibilityservice.AccessibilityService
import android.app.Activity
import android.app.AlertDialog
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.app.PendingIntent
import android.app.Service
import android.content.ClipData
import android.content.ClipDescription
import android.content.ContentProvider
import android.content.ContentValues
import android.content.ClipboardManager
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
import android.content.pm.ServiceInfo
import android.content.res.ColorStateList
import android.graphics.Color
import android.graphics.PixelFormat
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.RippleDrawable
import android.database.Cursor
import android.database.MatrixCursor
import android.net.ConnectivityManager
import android.net.Network
import android.net.NetworkCapabilities
import android.net.Uri
import android.net.wifi.WifiManager
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.IBinder
import android.os.Looper
import android.os.PowerManager
import android.os.ParcelFileDescriptor
import android.provider.DocumentsContract
import android.provider.OpenableColumns
import android.provider.Settings
import android.view.Gravity
import android.view.KeyEvent
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.WindowManager
import android.view.accessibility.AccessibilityEvent
import android.view.accessibility.AccessibilityNodeInfo
import android.webkit.MimeTypeMap
import android.widget.BaseAdapter
import android.widget.Button
import android.widget.EditText
import android.widget.LinearLayout
import android.widget.ListView
import android.widget.TextView
import android.widget.Toast
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedInputStream
import java.io.BufferedOutputStream
import java.io.DataInputStream
import java.io.DataOutputStream
import java.io.File
import java.io.FileInputStream
import java.io.FileNotFoundException
import java.io.FileOutputStream
import java.io.IOException
import java.io.InputStream
import java.io.RandomAccessFile
import java.nio.ByteBuffer
import java.security.MessageDigest
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.Inet4Address
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.NetworkInterface
import java.net.ServerSocket
import java.net.Socket
import java.net.SocketAddress
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale
import java.util.UUID
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.ExecutorService
import java.util.concurrent.Executors
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger

const val TCP_PORT = 45455
const val UDP_PORT = 45454
const val MAGIC = 0x4C434232
const val CLIP_AUTH = "com.example.myapp.clipfiles"

fun mimeForName(n: String): String {
    val dot = n.lastIndexOf('.')
    if (dot < 0 || dot >= n.length - 1) return "application/octet-stream"
    val m = MimeTypeMap.getSingleton().getMimeTypeFromExtension(n.substring(dot + 1).lowercase())
    return m ?: "application/octet-stream"
}

// ───────────────────────── data classes ─────────────────────────

class OutItem(
    val id: String,
    val isText: Boolean,
    val name: String,
    val uriStr: String,
    val text: String,
    val size: Long
)

class InItem(val isText: Boolean, val name: String, val path: String, val size: Long)

class Batch(val id: String, val from: String, val time: Long, val items: List<InItem>)

class Peer(val id: String, nameInit: String, ipInit: String) {
    @Volatile var name: String = nameInit
    @Volatile var ip: String = ipInit
    @Volatile var lastSeen: Long = 0L
    @Volatile var everSeen: Long = 0L
    @Volatile var selected: Boolean = true
    @Volatile var wasOnline: Boolean = false
    val sending = AtomicBoolean(false)

    fun online(): Boolean = System.currentTimeMillis() - lastSeen < 10000L
}

class Delivery(val batchId: String, val items: List<OutItem>, val created: Long)


class Row(val kind: Int, val text: String, val ref: String)

class Src(val stream: InputStream, val size: Long, val tmp: File?) {
    fun close() {
        try {
            stream.close()
        } catch (e: Exception) {
        }
        if (tmp != null) {
            try {
                tmp.delete()
            } catch (e: Exception) {
            }
        }
    }
}

fun fmtSize(n: Long): String {
    if (n < 1024L) return n.toString() + " B"
    val kb = n / 1024.0
    if (kb < 1024.0) return String.format(Locale.US, "%.1f KB", kb)
    val mb = kb / 1024.0
    if (mb < 1024.0) return String.format(Locale.US, "%.1f MB", mb)
    return String.format(Locale.US, "%.2f GB", mb / 1024.0)
}

// Asks Android (once) to let this app run in the background without being put to sleep.
fun askBatteryExemption(a: Activity, prefs: SharedPreferences) {
    try {
        if (prefs.getBoolean("battery_asked", false)) return
        prefs.edit().putBoolean("battery_asked", true).apply()
        val pm = a.getSystemService(Context.POWER_SERVICE) as PowerManager
        if (!pm.isIgnoringBatteryOptimizations(a.packageName)) {
            val i = Intent(Settings.ACTION_REQUEST_IGNORE_BATTERY_OPTIMIZATIONS)
            i.data = Uri.parse("package:" + a.packageName)
            a.startActivity(i)
        }
    } catch (e: Exception) {
    }
}

// ───────────────────────── core engine ─────────────────────────

// One row of the text list that is shown on screen (only the newest few are ever kept in memory).
class RecentLog(val index: Int, val offset: Long, val len: Long, val preview: String)

// Very compact, fast set of 64-bit fingerprints. Used to spot duplicate texts without keeping the texts in memory.
class LongSet(expected: Int) {
    private var table: LongArray = LongArray(1024)
    private var count = 0

    init {
        var c = 1024
        while (c.toLong() * 6L < expected.toLong() * 10L) c = c shl 1
        table = LongArray(c)
    }

    private fun slot(h: Long, mask: Int): Int = ((h xor (h ushr 32)).toInt()) and mask

    fun contains(raw: Long): Boolean {
        val h = if (raw == 0L) 1L else raw
        val mask = table.size - 1
        var i = slot(h, mask)
        while (true) {
            val v = table[i]
            if (v == 0L) return false
            if (v == h) return true
            i = (i + 1) and mask
        }
    }

    fun add(raw: Long) {
        val h = if (raw == 0L) 1L else raw
        if ((count + 1).toLong() * 10L > table.size.toLong() * 6L) grow()
        val mask = table.size - 1
        var i = slot(h, mask)
        while (true) {
            val v = table[i]
            if (v == 0L) {
                table[i] = h
                count++
                return
            }
            if (v == h) return
            i = (i + 1) and mask
        }
    }

    private fun grow() {
        val old = table
        val nt = LongArray(old.size * 2)
        val mask = nt.size - 1
        for (v in old) {
            if (v != 0L) {
                var i = slot(v, mask)
                while (nt[i] != 0L) i = (i + 1) and mask
                nt[i] = v
            }
        }
        table = nt
    }
}

class Core(val ctx: Context) {
    val handler = Handler(Looper.getMainLooper())
    val prefs: SharedPreferences = ctx.getSharedPreferences("lanclip", Context.MODE_PRIVATE)
    val pool: ExecutorService = Executors.newCachedThreadPool()
    val peers = ConcurrentHashMap<String, Peer>()
    val staged = ArrayList<OutItem>()
    val inbox = ArrayList<Batch>()
    // ---- text list: stored on disk, so it stays fast with hundreds of MB / GB of text ----
    val logExec: ExecutorService = Executors.newSingleThreadExecutor()
    val logDat: File = File(ctx.filesDir, "textlog.dat")
    val logIdx: File = File(ctx.filesDir, "textlog.idx")
    private var logHashes = LongSet(0)
    private var logSize = 0L
    private var logN = 0
    private val recentBuf = ArrayList<RecentLog>()
    @Volatile var logCount: Int = 0
    @Volatile var recentLog: List<RecentLog> = emptyList()
    @Volatile var logLoading: Boolean = true
    private val logChangeScheduled = AtomicBoolean(false)
    private val savingLog = AtomicBoolean(false)
    val inboxDir: File = File(ctx.filesDir, "inbox")
    val myId: String = loadId()
    @Volatile var myName: String = prefs.getString("name", null) ?: (Build.MODEL ?: "Android")
    @Volatile var onChange: (() -> Unit)? = null
    @Volatile var statusListener: ((String) -> Unit)? = null
    @Volatile var lastStatus: String = "Starting..."
    @Volatile var running: Boolean = false
    @Volatile var gen: Int = 0
    @Volatile private var serverSock: ServerSocket? = null
    @Volatile private var udpSock: DatagramSocket? = null
    private val statusScheduled = AtomicBoolean(false)
    private val counter = AtomicInteger(0)
    val pending = ConcurrentHashMap<String, ArrayList<Delivery>>()
    private val seenIds = LinkedHashSet<String>()
    @Volatile private var annSock: DatagramSocket? = null
    private var cpuLock: PowerManager.WakeLock? = null
    @Volatile var lastErr: String = ""
    @Volatile var ownSetAt: Long = 0L
    @Volatile private var lastClipTs: Long = 0L
    @Volatile private var lastSigVal: String = ""
    @Volatile private var lastSigTime: Long = 0L
    private var multicastLock: WifiManager.MulticastLock? = null
    private var wifiLock: WifiManager.WifiLock? = null
    @Volatile private var localIpCache: Set<String> = emptySet()
    @Volatile private var localIpAt: Long = 0L

    init {
        inboxDir.mkdirs()
        loadState()
        logExec.execute { loadLog() }
        loadPeers()
    }

    private fun loadId(): String {
        val s = prefs.getString("id", null)
        if (s != null) return s
        val n = UUID.randomUUID().toString()
        prefs.edit().putString("id", n).commit()
        return n
    }

    fun newId(): String = UUID.randomUUID().toString()

    fun folderUri(): String? = prefs.getString("folder", null)

    fun setFolder(s: String) {
        prefs.edit().putString("folder", s).apply()
    }

    fun setName(n: String) {
        myName = n
        prefs.edit().putString("name", n).apply()
        changed()
    }

    // ---- UI notifications (throttled, never blocks) ----

    fun status(msg: String) {
        lastStatus = msg
        if (statusScheduled.compareAndSet(false, true)) {
            handler.postDelayed({
                statusScheduled.set(false)
                statusListener?.invoke(lastStatus)
            }, 120)
        }
    }

    fun changed() {
        handler.post { onChange?.invoke() }
    }

    // ---- start networking ----

    fun enabled(): Boolean = prefs.getBoolean("enabled", true)

    fun setEnabled(on: Boolean) {
        prefs.edit().putBoolean("enabled", on).apply()
        if (on) {
            start()
            try {
                ctx.startForegroundService(Intent(ctx, KeepAliveService::class.java))
            } catch (e: Exception) {
            }
            status("LAN Clipboard is ON.")
        } else {
            try {
                ctx.stopService(Intent(ctx, KeepAliveService::class.java))
            } catch (e: Exception) {
            }
            stop()
            status("LAN Clipboard is OFF - nothing is sent or received.")
        }
        changed()
    }

    fun start() {
        if (!enabled()) return
        if (running) return
        running = true
        gen += 1
        val g = gen
        try {
            val wm = ctx.applicationContext.getSystemService(Context.WIFI_SERVICE) as WifiManager
            val ml = wm.createMulticastLock("lanclip")
            ml.setReferenceCounted(false)
            ml.acquire()
            multicastLock = ml
            val wl = wm.createWifiLock(WifiManager.WIFI_MODE_FULL_HIGH_PERF, "lanclip")
            wl.setReferenceCounted(false)
            wl.acquire()
            wifiLock = wl
        } catch (e: Exception) {
        }
        try {
            val pm = ctx.applicationContext.getSystemService(Context.POWER_SERVICE) as PowerManager
            val cl = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "lanclip:cpu")
            cl.setReferenceCounted(false)
            cl.acquire()
            cpuLock = cl
        } catch (e: Exception) {
        }
        pool.execute { serverLoop(g) }
        pool.execute { udpListen(g) }
        pool.execute { announceLoop(g) }
        kickAll()
        status("Ready. Open this app on other devices on the same Wi-Fi.")
    }

    fun stop() {
        if (!running) return
        running = false
        gen += 1
        try {
            serverSock?.close()
        } catch (e: Exception) {
        }
        try {
            udpSock?.close()
        } catch (e: Exception) {
        }
        try {
            multicastLock?.release()
        } catch (e: Exception) {
        }
        try {
            wifiLock?.release()
        } catch (e: Exception) {
        }
        try {
            cpuLock?.release()
        } catch (e: Exception) {
        }
        changed()
    }

    // ---- network helpers ----

    // The Wi-Fi network. Sockets are bound to it so that LAN traffic never goes out over mobile data.
    @Suppress("DEPRECATION")
    private fun wifiNetwork(): Network? {
        try {
            val cm = ctx.getSystemService(Context.CONNECTIVITY_SERVICE) as ConnectivityManager
            for (n in cm.allNetworks) {
                val caps = cm.getNetworkCapabilities(n) ?: continue
                if (caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI) ||
                    caps.hasTransport(NetworkCapabilities.TRANSPORT_ETHERNET)
                ) return n
            }
        } catch (e: Exception) {
        }
        return null
    }

    // True when the address belongs to this phone itself.
    fun isLocalIp(ip: String): Boolean {
        val now = System.currentTimeMillis()
        if (now - localIpAt > 5000L) {
            val set = HashSet<String>()
            try {
                val en = NetworkInterface.getNetworkInterfaces()
                while (en != null && en.hasMoreElements()) {
                    val ni = en.nextElement()
                    for (ia in ni.interfaceAddresses) {
                        val a = ia.address
                        if (a is Inet4Address) {
                            val h = a.hostAddress
                            if (h != null) set.add(h)
                        }
                    }
                }
            } catch (e: Exception) {
            }
            localIpCache = set
            localIpAt = now
        }
        return localIpCache.contains(ip)
    }

    private fun removePeerObj(p: Peer) {
        peers.remove(p.id)
        pending.remove(p.id)
    }

    // One physical device must appear only once: same address = same device,
    // and an old (not seen) entry with the same name is a leftover of a reinstall.
    private fun dedupe(keep: Peer): Boolean {
        var removed = false
        for (o in ArrayList<Peer>(peers.values)) {
            if (o.id == keep.id) continue
            val sameIp = o.ip == keep.ip
            val sameNameStale = o.name == keep.name && !o.online()
            if (sameIp || sameNameStale) {
                removePeerObj(o)
                removed = true
            }
        }
        return removed
    }

    fun forgetPeer(id: String) {
        val p = peers[id] ?: return
        removePeerObj(p)
        savePeers()
        changed()
    }

    // ---- discovery ----

    private fun helloBytes(reply: Boolean): ByteArray {
        val msg = "LANCLIP2|" + myId + "|" + myName.replace("|", " ") + "|" + (if (reply) "1" else "0")
        return msg.toByteArray(Charsets.UTF_8)
    }

    private fun broadcastAddresses(): List<InetAddress> {
        val list = ArrayList<InetAddress>()
        try {
            list.add(InetAddress.getByName("255.255.255.255"))
        } catch (e: Exception) {
        }
        try {
            val en = NetworkInterface.getNetworkInterfaces()
            while (en != null && en.hasMoreElements()) {
                val ni = en.nextElement()
                if (!ni.isUp || ni.isLoopback) continue
                for (ia in ni.interfaceAddresses) {
                    val b = ia.broadcast
                    if (b != null) list.add(b)
                }
            }
        } catch (e: Exception) {
        }
        return list
    }

    // Every address of the local /24 network. Used when the router blocks broadcast packets.
    private fun sweepAddresses(): List<InetAddress> {
        val list = ArrayList<InetAddress>()
        try {
            val en = NetworkInterface.getNetworkInterfaces()
            while (en != null && en.hasMoreElements()) {
                val ni = en.nextElement()
                if (!ni.isUp || ni.isLoopback) continue
                for (ia in ni.interfaceAddresses) {
                    val a = ia.address
                    if (a !is Inet4Address) continue
                    if (!a.isSiteLocalAddress) continue
                    val b = a.address
                    val me = b[3].toInt() and 0xFF
                    for (h in 1..254) {
                        if (h == me) continue
                        val nb = byteArrayOf(b[0], b[1], b[2], h.toByte())
                        list.add(InetAddress.getByAddress(nb))
                    }
                }
            }
        } catch (e: Exception) {
        }
        return list
    }

    private fun announceLoop(g: Int) {
        var sock: DatagramSocket? = null
        var boundNet: Network? = null
        var tick = 0
        try {
            while (running && gen == g) {
                try {
                    val net = wifiNetwork()
                    if (sock == null || net != boundNet) {
                        try {
                            sock?.close()
                        } catch (e: Exception) {
                        }
                        val ns = DatagramSocket()
                        ns.broadcast = true
                        try {
                            if (net != null) net.bindSocket(ns)
                        } catch (e: Exception) {
                        }
                        sock = ns
                        boundNet = net
                        annSock = ns
                    }
                    val s = sock
                    if (s != null) {
                        val data = helloBytes(false)
                        for (addr in broadcastAddresses()) {
                            try {
                                s.send(DatagramPacket(data, data.size, addr, UDP_PORT))
                            } catch (e: Exception) {
                            }
                        }
                        if (tick < 3 || tick % 8 == 0) {
                            for (addr in sweepAddresses()) {
                                try {
                                    s.send(DatagramPacket(data, data.size, addr, UDP_PORT))
                                } catch (e: Exception) {
                                }
                            }
                        }
                        val now = System.currentTimeMillis()
                        var flip = false
                        for (p in peers.values) {
                            try {
                                s.send(DatagramPacket(data, data.size, InetAddress.getByName(p.ip), UDP_PORT))
                            } catch (e: Exception) {
                            }
                            val on = now - p.lastSeen < 10000L
                            if (on != p.wasOnline) {
                                p.wasOnline = on
                                flip = true
                            }
                            kick(p)
                        }
                        if (flip) changed()
                        tick += 1
                        if (tick % 150 == 0) savePeers()
                    }
                } catch (e: Exception) {
                    status("Discovery error: " + e.message)
                }
                try {
                    Thread.sleep(2000)
                } catch (e: InterruptedException) {
                }
            }
        } finally {
            annSock = null
            try {
                sock?.close()
            } catch (e: Exception) {
            }
        }
    }

    private fun udpListen(g: Int) {
        while (running && gen == g) {
            var ds: DatagramSocket? = null
            try {
                val s = DatagramSocket(null as SocketAddress?)
                ds = s
                udpSock = s
                s.reuseAddress = true
                s.broadcast = true
                s.bind(InetSocketAddress(UDP_PORT))
                val buf = ByteArray(512)
                while (running && gen == g) {
                    val pk = DatagramPacket(buf, buf.size)
                    s.receive(pk)
                    val msg = String(pk.data, 0, pk.length, Charsets.UTF_8)
                    val parts = msg.split("|")
                    if (parts.size >= 3 && parts[0] == "LANCLIP2" && parts[1] != myId) {
                        val ip = pk.address.hostAddress
                        if (ip != null) {
                            val wasOff = onPeerSeen(parts[1], parts[2], ip)
                            val ann = annSock
                            if (wasOff && ann != null && parts.size >= 4 && parts[3] == "0") {
                                try {
                                    val d = helloBytes(true)
                                    ann.send(DatagramPacket(d, d.size, pk.address, UDP_PORT))
                                } catch (e: Exception) {
                                }
                            }
                        }
                    }
                }
            } catch (e: Exception) {
                try {
                    Thread.sleep(2000)
                } catch (e2: InterruptedException) {
                }
            } finally {
                try {
                    ds?.close()
                } catch (e: Exception) {
                }
            }
        }
    }

    // Returns true when the device was new or had been offline (so we answer it right away).
    private fun onPeerSeen(id: String, name: String, ip: String): Boolean {
        if (id == myId || isLocalIp(ip)) return false
        val now = System.currentTimeMillis()
        val existing = peers[id]
        if (existing == null) {
            val np = Peer(id, name, ip)
            np.lastSeen = now
            np.everSeen = now
            np.wasOnline = true
            // Reinstalled phone: take over the settings of its old entry, then drop the old entry.
            for (o in ArrayList<Peer>(peers.values)) {
                if (o.ip == ip || (o.name == name && !o.online())) np.selected = o.selected
            }
            peers[id] = np
            dedupe(np)
            savePeers()
            status("Device found: " + name)
            changed()
            kick(np)
            return true
        }
        val wasOff = now - existing.lastSeen >= 10000L
        existing.lastSeen = now
        existing.everSeen = now
        var chg = false
        if (existing.ip != ip || existing.name != name) {
            existing.ip = ip
            existing.name = name
            chg = true
        }
        if (dedupe(existing)) chg = true
        if (wasOff) {
            existing.wasOnline = true
            chg = true
            status("Device online: " + name)
        }
        if (chg) {
            savePeers()
            changed()
            kick(existing)
        }
        return wasOff
    }

    // ---- receiving ----

    private fun serverLoop(g: Int) {
        while (running && gen == g) {
            var ss: ServerSocket? = null
            try {
                val s = ServerSocket()
                ss = s
                serverSock = s
                s.reuseAddress = true
                s.bind(InetSocketAddress(TCP_PORT), 50)
                while (running && gen == g) {
                    val c = s.accept()
                    pool.execute { handleIncoming(c) }
                }
            } catch (e: Exception) {
                if (running && gen == g) status("Listen error: " + e.message)
                try {
                    Thread.sleep(2000)
                } catch (e2: InterruptedException) {
                }
            } finally {
                try {
                    ss?.close()
                } catch (e: Exception) {
                }
            }
        }
    }

    private fun alreadyGot(id: String): Boolean {
        synchronized(seenIds) {
            return seenIds.contains(id)
        }
    }

    private fun markGot(id: String) {
        synchronized(seenIds) {
            seenIds.add(id)
            if (seenIds.size > 200) {
                val iter = seenIds.iterator()
                iter.next()
                iter.remove()
            }
        }
    }

    private fun handleIncoming(s: Socket) {
        var batchDir: File? = null
        try {
            s.soTimeout = 60000
            s.tcpNoDelay = true
            val input = DataInputStream(BufferedInputStream(s.getInputStream(), 65536))
            val os = s.getOutputStream()
            if (input.readInt() != MAGIC) return
            val fromId = input.readUTF()
            val fromName = input.readUTF()
            val bid = input.readUTF()
            try {
                val ra = s.inetAddress?.hostAddress
                if (ra != null) onPeerSeen(fromId, fromName, ra)
            } catch (e: Exception) {
            }
            val count = input.readInt()
            if (count < 0 || count > 10000) return
            if (alreadyGot(bid)) {
                os.write(2)
                os.flush()
                return
            }
            os.write(0)
            os.flush()
            val batchId = System.currentTimeMillis().toString() + "_" + counter.incrementAndGet().toString()
            val dir = File(inboxDir, batchId)
            dir.mkdirs()
            batchDir = dir
            val items = ArrayList<InItem>()
            val buf = ByteArray(65536)
            for (i in 0 until count) {
                val isText = input.readByte().toInt() == 1
                val name = input.readUTF()
                val size = input.readLong()
                val f = File(dir, i.toString() + ".dat")
                var remaining = size
                var lastPct = -1
                FileOutputStream(f).use { out ->
                    while (remaining > 0L) {
                        val want = minOf(buf.size.toLong(), remaining).toInt()
                        val n = input.read(buf, 0, want)
                        if (n < 0) throw IOException("connection closed")
                        out.write(buf, 0, n)
                        remaining -= n.toLong()
                        if (size > 0L) {
                            val pct = (((size - remaining) * 100L) / size).toInt()
                            if (pct != lastPct) {
                                lastPct = pct
                                status("Receiving from " + fromName + ": " + pct.toString() + "%")
                            }
                        }
                    }
                }
                items.add(InItem(isText, name, f.absolutePath, size))
            }
            os.write(1)
            os.flush()
            markGot(bid)
            val batch = Batch(batchId, fromName, System.currentTimeMillis(), items)
            handler.post { addBatch(batch) }
        } catch (e: Exception) {
            status("Receive failed: " + e.message)
            try {
                batchDir?.deleteRecursively()
            } catch (e2: Exception) {
            }
        } finally {
            try {
                s.close()
            } catch (e: Exception) {
            }
        }
    }

    private fun addBatch(b: Batch) {
        inbox.add(0, b)
        while (inbox.size > 10) {
            val old = inbox.removeAt(inbox.size - 1)
            try {
                File(inboxDir, old.id).deleteRecursively()
            } catch (e: Exception) {
            }
        }
        saveInbox()
        var files = 0
        var texts = 0
        for (it2 in b.items) {
            if (it2.isText) texts++ else files++
        }
        putBatchOnClipboard(b)
        status("Received from " + b.from + ": " + files.toString() + " file(s), " + texts.toString() + " text(s). Now long-press in any app and tap Paste.")
        logTexts(b)
        changed()
    }

    // =====================================================================
    // TEXT LIST (disk based, never blocks the screen)
    //   textlog.dat : [8 bytes length][text bytes] ... one record after another
    //   textlog.idx : [8 bytes offset][8 bytes fingerprint] per record
    // Only the fingerprints (8 bytes per text) and the newest 100 previews live in memory.
    // All work happens on one background thread (logExec).
    // =====================================================================

    // Called on the main thread; returns immediately.
    private fun logTexts(b: Batch) {
        val files = ArrayList<File>()
        for (it2 in b.items) {
            if (it2.isText) files.add(File(it2.path))
        }
        if (files.isEmpty()) return
        logExec.execute {
            var dup = false
            var added = false
            for (f in files) {
                try {
                    val r = addLogFile(f)
                    if (r == 0) added = true
                    if (r == 1) dup = true
                } catch (e: Exception) {
                }
            }
            if (dup) handler.post { notifyDuplicate() }
            if (added || dup) publishLog()
        }
    }

    // 0 = added, 1 = duplicate, 2 = skipped (empty / missing)
    private fun addLogFile(f: File): Int {
        if (!f.exists()) return 2
        val h = hashText(f)
        if (h == 0L) return 2
        if (logHashes.contains(h)) return 1
        appendRecord(f, h)
        return 0
    }

    // Fingerprint of a text. Small texts ignore spaces/new-lines at the start and end. Big texts are read in pieces.
    private fun hashText(f: File): Long {
        val md = MessageDigest.getInstance("SHA-256")
        if (f.length() <= 65536L) {
            val s = String(f.readBytes(), Charsets.UTF_8).trim()
            if (s.isEmpty()) return 0L
            md.update(s.toByteArray(Charsets.UTF_8))
        } else {
            val ins = FileInputStream(f)
            try {
                val buf = ByteArray(65536)
                while (true) {
                    val n = ins.read(buf)
                    if (n < 0) break
                    md.update(buf, 0, n)
                }
            } finally {
                ins.close()
            }
        }
        val d = md.digest()
        var h = 0L
        for (k in 0 until 8) h = (h shl 8) or (d[k].toLong() and 0xFFL)
        return if (h == 0L) 1L else h
    }

    private fun previewOf(b: ByteArray, len: Long): String {
        var s = String(b, Charsets.UTF_8).replace("\r", " ").replace("\n", " ").trim()
        if (s.length > 80) s = s.substring(0, 80) + "..."
        if (len > 100000L) s += "   [" + fmtSize(len) + "]"
        return s
    }

    private fun appendRecord(f: File, h: Long) {
        val off = logSize
        val len = f.length()
        try {
            val bo = BufferedOutputStream(FileOutputStream(logDat, true), 65536)
            try {
                bo.write(ByteBuffer.allocate(8).putLong(len).array())
                val ins = FileInputStream(f)
                try {
                    val buf = ByteArray(65536)
                    var left = len
                    while (left > 0L) {
                        val r = ins.read(buf, 0, minOf(buf.size.toLong(), left).toInt())
                        if (r < 0) throw IOException("text file ended early")
                        bo.write(buf, 0, r)
                        left -= r.toLong()
                    }
                } finally {
                    ins.close()
                }
                bo.flush()
            } finally {
                bo.close()
            }
            val io = FileOutputStream(logIdx, true)
            try {
                io.write(ByteBuffer.allocate(16).putLong(off).putLong(h).array())
            } finally {
                io.close()
            }
        } catch (e: Exception) {
            try {
                val raf = RandomAccessFile(logDat, "rw")
                try {
                    raf.setLength(off)
                } finally {
                    raf.close()
                }
            } catch (e2: Exception) {
            }
            throw e
        }
        logSize = off + 8L + len
        logHashes.add(h)
        val pb = ByteArray(minOf(len, 400L).toInt())
        try {
            val pin = FileInputStream(f)
            try {
                var got = 0
                while (got < pb.size) {
                    val r = pin.read(pb, got, pb.size - got)
                    if (r < 0) break
                    got += r
                }
            } finally {
                pin.close()
            }
        } catch (e: Exception) {
        }
        recentBuf.add(RecentLog(logN, off, len, previewOf(pb, len)))
        while (recentBuf.size > 100) recentBuf.removeAt(0)
        logN++
    }

    // Copies the small state to the screen (cheap) and asks for a redraw, at most ~5 times a second.
    private fun publishLog() {
        recentLog = ArrayList(recentBuf)
        logCount = logN
        if (logChangeScheduled.compareAndSet(false, true)) {
            handler.postDelayed({
                logChangeScheduled.set(false)
                onChange?.invoke()
            }, 200L)
        }
    }

    // Runs once at start-up on the background thread.
    private fun loadLog() {
        try {
            var n = (logIdx.length() / 16L).toInt()
            var end = 0L
            val datLen = logDat.length()
            // repair after a crash: drop records whose text is not completely on disk
            if (n > 0) {
                val ri = RandomAccessFile(logIdx, "r")
                val rd = RandomAccessFile(logDat, "r")
                try {
                    var searching = true
                    while (searching && n > 0) {
                        ri.seek((n - 1).toLong() * 16L)
                        val off = ri.readLong()
                        var good = false
                        if (off >= 0L && off + 8L <= datLen) {
                            rd.seek(off)
                            val len = rd.readLong()
                            if (len >= 0L && off + 8L + len <= datLen) {
                                end = off + 8L + len
                                good = true
                            }
                        }
                        if (good) searching = false else n--
                    }
                } finally {
                    ri.close()
                    rd.close()
                }
            }
            if (logIdx.exists() && logIdx.length() != n.toLong() * 16L) {
                val raf = RandomAccessFile(logIdx, "rw")
                try {
                    raf.setLength(n.toLong() * 16L)
                } finally {
                    raf.close()
                }
            }
            if (logDat.exists() && logDat.length() != end) {
                val raf = RandomAccessFile(logDat, "rw")
                try {
                    raf.setLength(end)
                } finally {
                    raf.close()
                }
            }
            logSize = end
            logN = n
            val hs = LongSet(n)
            if (n > 0) {
                val di = DataInputStream(BufferedInputStream(FileInputStream(logIdx), 1 shl 20))
                try {
                    for (k in 0 until n) {
                        di.readLong()
                        hs.add(di.readLong())
                    }
                } finally {
                    di.close()
                }
            }
            logHashes = hs
            recentBuf.clear()
            if (n > 0) {
                val ri = RandomAccessFile(logIdx, "r")
                val rd = RandomAccessFile(logDat, "r")
                try {
                    for (k in maxOf(0, n - 100) until n) {
                        ri.seek(k.toLong() * 16L)
                        val off = ri.readLong()
                        rd.seek(off)
                        val len = rd.readLong()
                        val pb = ByteArray(minOf(len, 400L).toInt())
                        rd.readFully(pb)
                        recentBuf.add(RecentLog(k, off, len, previewOf(pb, len)))
                    }
                } finally {
                    ri.close()
                    rd.close()
                }
            }
        } catch (e: Exception) {
        }
        // texts saved by the earlier (small) version of this feature
        try {
            val old = File(ctx.filesDir, "textlog.json")
            if (old.exists()) {
                val arr = JSONArray(old.readText(Charsets.UTF_8))
                val tmp = File(ctx.cacheDir, "textlog_migrate.tmp")
                for (k in 0 until arr.length()) {
                    try {
                        tmp.writeText(arr.getString(k), Charsets.UTF_8)
                        addLogFile(tmp)
                    } catch (e: Exception) {
                    }
                }
                tmp.delete()
                old.delete()
            }
        } catch (e: Exception) {
        }
        logLoading = false
        publishLog()
    }

    // Shows a "duplicate" message for only 0.5 seconds (main thread).
    private fun notifyDuplicate() {
        status("Duplicate text - not added to the list")
        try {
            val t = Toast.makeText(ctx, "Duplicate text - not added", Toast.LENGTH_SHORT)
            t.show()
            handler.postDelayed({
                try {
                    t.cancel()
                } catch (e: Exception) {
                }
            }, 500L)
        } catch (e: Exception) {
        }
    }

    private fun toastMain(m: String) {
        handler.post {
            try {
                Toast.makeText(ctx, m, Toast.LENGTH_SHORT).show()
            } catch (e: Exception) {
            }
        }
    }

    fun clearTextLog() {
        logExec.execute {
            try {
                logDat.delete()
                logIdx.delete()
            } catch (e: Exception) {
            }
            logHashes = LongSet(0)
            logSize = 0L
            logN = 0
            recentBuf.clear()
            publishLog()
            status("Text list cleared.")
        }
    }

    // Puts one text from the list on the clipboard (read from disk in the background).
    fun copyLogEntry(offset: Long, len: Long) {
        if (len > 500000L) {
            toastMain("This text is too big for the clipboard (" + fmtSize(len) + "). Use Save Texts.")
            return
        }
        pool.execute {
            try {
                val raf = RandomAccessFile(logDat, "r")
                try {
                    raf.seek(offset + 8L)
                    val bytes = ByteArray(len.toInt())
                    raf.readFully(bytes)
                    val s = String(bytes, Charsets.UTF_8)
                    handler.post {
                        setClipboardText(s)
                        try {
                            Toast.makeText(ctx, "Copied! Now long-press in any app and tap Paste", Toast.LENGTH_SHORT).show()
                        } catch (e: Exception) {
                        }
                    }
                } finally {
                    raf.close()
                }
            } catch (e: Exception) {
                toastMain("Could not read that text")
            }
        }
    }

    // Streams the whole list into the file you picked, in pieces, with progress. Never loads it all into memory.
    fun saveLogTo(u: Uri) {
        if (!savingLog.compareAndSet(false, true)) {
            toastMain("Already saving...")
            return
        }
        logExec.execute {
            val limit = logSize
            val n = logN
            pool.execute {
                var err = ""
                try {
                    val os = ctx.contentResolver.openOutputStream(u, "wt")
                    if (os == null) throw IOException("cannot open the file")
                    val out = BufferedOutputStream(os, 262144)
                    val din = DataInputStream(BufferedInputStream(FileInputStream(logDat), 262144))
                    try {
                        val buf = ByteArray(262144)
                        val sep = "\n\n".toByteArray(Charsets.UTF_8)
                        var pos = 0L
                        var first = true
                        var lastPct = -1
                        while (pos < limit) {
                            val len = din.readLong()
                            pos += 8L
                            if (!first) out.write(sep)
                            first = false
                            var rem = len
                            while (rem > 0L) {
                                val r = din.read(buf, 0, minOf(buf.size.toLong(), rem).toInt())
                                if (r < 0) throw IOException("text list ended early")
                                out.write(buf, 0, r)
                                rem -= r.toLong()
                                pos += r.toLong()
                            }
                            val pct = if (limit > 0L) ((pos * 100L) / limit).toInt() else 100
                            if (pct != lastPct) {
                                lastPct = pct
                                status("Saving texts: " + pct.toString() + "%")
                            }
                        }
                        out.flush()
                    } finally {
                        try {
                            din.close()
                        } catch (e: Exception) {
                        }
                        try {
                            out.close()
                        } catch (e: Exception) {
                        }
                    }
                } catch (e: Exception) {
                    err = e.message ?: "error"
                }
                savingLog.set(false)
                if (err.isEmpty()) {
                    status("Saved " + n.toString() + " text(s)  -  " + fmtSize(limit))
                    toastMain("Saved " + n.toString() + " text(s)  -  " + fmtSize(limit))
                } else {
                    status("Save failed: " + err)
                    toastMain("Save failed: " + err)
                }
            }
        }
    }

    private fun applyTextToClipboard(b: Batch) {
        try {
            val parts = ArrayList<String>()
            for (it2 in b.items) {
                if (it2.isText && it2.size <= 500000L) {
                    val f = File(it2.path)
                    if (f.exists()) parts.add(String(f.readBytes(), Charsets.UTF_8))
                }
            }
            if (parts.isNotEmpty()) setClipboardText(parts.joinToString("\n"))
        } catch (e: Exception) {
        }
    }

    fun setClipboardText(t: String) {
        try {
            val cm = ctx.getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            ownSetAt = System.currentTimeMillis()
            cm.setPrimaryClip(ClipData.newPlainText("LAN Clipboard", t))
        } catch (e: Exception) {
        }
    }

    fun findBatch(id: String): Batch? {
        for (x in inbox) {
            if (x.id == id) return x
        }
        return null
    }

    fun putBatchOnClipboard(b: Batch): Boolean {
        try {
            var clip: ClipData? = null
            for ((idx, item) in b.items.withIndex()) {
                val ci: ClipData.Item
                val mime: String
                if (item.isText) {
                    val f = File(item.path)
                    if (!f.exists() || f.length() > 500000L) continue
                    ci = ClipData.Item(String(f.readBytes(), Charsets.UTF_8))
                    mime = "text/plain"
                } else {
                    var nm = item.name
                    if (nm.isEmpty()) nm = "file"
                    val uri = Uri.Builder()
                        .scheme("content")
                        .authority(CLIP_AUTH)
                        .appendPath(b.id)
                        .appendPath(idx.toString())
                        .appendPath(nm)
                        .build()
                    ci = ClipData.Item(uri)
                    mime = mimeForName(nm)
                }
                val cur = clip
                if (cur == null) {
                    clip = ClipData(ClipDescription("LAN Clipboard", arrayOf(mime)), ci)
                } else {
                    cur.addItem(ctx.contentResolver, ci)
                }
            }
            val fin = clip ?: return false
            val cm = ctx.getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            ownSetAt = System.currentTimeMillis()
            cm.setPrimaryClip(fin)
            return true
        } catch (e: Exception) {
            return false
        }
    }

    // Reads the clipboard (works only when this app has focus) and sends it.
    // Returns 1 = sent, 2 = already sent / our own clip, 0 = nothing readable.
    fun sendCurrentClipboard(c: Context): Int {
        if (!enabled()) return 2
        try {
            val cm = c.getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            val ts: Long = cm.primaryClipDescription?.timestamp ?: 0L
            if (ts != 0L && ts == lastClipTs) return 2
            val clip = cm.primaryClip ?: return 0
            if (clip.itemCount == 0) return 0
            val lbl = clip.description.label
            if (lbl != null && lbl.toString() == "LAN Clipboard") {
                lastClipTs = ts
                return 2
            }
            val uris = ArrayList<Uri>()
            val texts = ArrayList<String>()
            val sb = StringBuilder()
            for (k in 0 until clip.itemCount) {
                val item = clip.getItemAt(k)
                val u = item.uri
                if (u != null && u.scheme == "content") {
                    uris.add(u)
                    sb.append(u.toString()).append('|')
                } else {
                    val t = item.coerceToText(c)
                    if (t != null && t.isNotEmpty()) {
                        texts.add(t.toString())
                        sb.append(t.toString()).append('|')
                    }
                }
            }
            if (uris.isEmpty() && texts.isEmpty()) return 0
            val sig = sb.length.toString() + ":" + sb.toString().hashCode().toString()
            val nowT = System.currentTimeMillis()
            lastClipTs = ts
            if (nowT - ownSetAt < 1200L) return 2
            if (sig == lastSigVal && nowT - lastSigTime < 1000L) return 2
            lastSigVal = sig
            lastSigTime = nowT
            copyFiles(uris, texts)
            return 1
        } catch (e: Exception) {
            return 0
        }
    }

    // ---- "Copied" confirmation: shown for 0.2 second on every copy ----

    private var flashToast: Toast? = null
    @Volatile var flasher: ((String) -> Unit)? = null

    fun flash(msg: String) {
        val f = flasher
        if (f != null) {
            try {
                f(msg)
                return
            } catch (e: Exception) {
            }
        }
        handler.post {
            try {
                flashToast?.cancel()
                val t = Toast.makeText(ctx, msg, Toast.LENGTH_SHORT)
                flashToast = t
                t.show()
                handler.postDelayed({
                    try {
                        t.cancel()
                    } catch (e: Exception) {
                    }
                }, 200)
            } catch (e: Exception) {
            }
        }
    }

    // ---- copying (staging + sending) ----

    fun copyFiles(uris: List<Uri>, texts: List<String>) {
        if (!enabled()) {
            status("LAN Clipboard is OFF - turn it ON first.")
            return
        }
        flash("Copied \u2713")
        pool.execute {
            val list = ArrayList<OutItem>()
            for (u in uris) {
                var name = "file"
                var size = -1L
                try {
                    val cur = ctx.contentResolver.query(u, null, null, null, null)
                    if (cur != null) {
                        cur.use { c ->
                            if (c.moveToFirst()) {
                                val ni = c.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                                if (ni >= 0 && !c.isNull(ni)) name = c.getString(ni)
                                val si = c.getColumnIndex(OpenableColumns.SIZE)
                                if (si >= 0 && !c.isNull(si)) size = c.getLong(si)
                            }
                        }
                    }
                } catch (e: Exception) {
                }
                if (!name.contains('.')) {
                    var ext: String? = null
                    try {
                        val t = ctx.contentResolver.getType(u)
                        if (t != null) ext = MimeTypeMap.getSingleton().getExtensionFromMimeType(t)
                    } catch (e: Exception) {
                    }
                    if (ext != null) name = name + "." + ext
                }
                list.add(OutItem(newId(), false, name, u.toString(), "", size))
            }
            for (t in texts) {
                list.add(OutItem(newId(), true, "text", "", t, t.toByteArray(Charsets.UTF_8).size.toLong()))
            }
            handler.post { stageAndSend(list) }
        }
    }

    private fun stageAndSend(list: List<OutItem>) {
        if (list.isEmpty()) return
        staged.clear()
        staged.addAll(list)
        saveStaged()
        changed()
        resend()
    }

    fun resend() {
        if (!enabled()) {
            status("LAN Clipboard is OFF - turn it ON first.")
            return
        }
        if (staged.isEmpty()) {
            status("Nothing copied yet.")
            return
        }
        val items = ArrayList<OutItem>(staged)
        var online = 0
        val offline = ArrayList<String>()
        for (p in peers.values) {
            if (!p.selected) continue
            if (p.online()) online++ else offline.add(p.name)
            enqueue(p, Delivery(newId(), items, System.currentTimeMillis()))
        }
        if (online == 0 && offline.isEmpty()) {
            status("Copied. No other device found yet - open the app on the other phone (same Wi-Fi) and copy again.")
        } else if (online == 0) {
            status("Copied. " + offline.joinToString(", ") + " not seen right now - will send automatically when it appears.")
        }
    }

    private fun openSource(item: OutItem): Src {
        val uri = Uri.parse(item.uriStr)
        if (item.size >= 0L) {
            val st = ctx.contentResolver.openInputStream(uri) ?: throw IOException("cannot open " + item.name)
            return Src(st, item.size, null)
        }
        val tmp = File(ctx.cacheDir, "tmp_" + System.nanoTime().toString())
        val ins = ctx.contentResolver.openInputStream(uri) ?: throw IOException("cannot open " + item.name)
        val buf = ByteArray(65536)
        ins.use { i ->
            FileOutputStream(tmp).use { o ->
                while (true) {
                    val n = i.read(buf)
                    if (n < 0) break
                    o.write(buf, 0, n)
                }
            }
        }
        return Src(FileInputStream(tmp), tmp.length(), tmp)
    }

    private fun sendOnce(p: Peer, d: Delivery): Boolean {
        val items = d.items
        val s = Socket()
        try {
            try {
                wifiNetwork()?.bindSocket(s)
            } catch (e: Exception) {
            }
            s.tcpNoDelay = true
            s.connect(InetSocketAddress(p.ip, TCP_PORT), 3000)
            s.soTimeout = 60000
            val out = DataOutputStream(BufferedOutputStream(s.getOutputStream(), 65536))
            val inp = s.getInputStream()
            out.writeInt(MAGIC)
            out.writeUTF(myId)
            out.writeUTF(myName)
            out.writeUTF(d.batchId)
            out.writeInt(items.size)
            out.flush()
            val first = inp.read()
            if (first < 0) throw IOException("no reply")
            if (first == 2) {
                status("Sent " + items.size.toString() + " item(s) to " + p.name + " - done")
                return true
            }
            var total = 0L
            for (item in items) {
                total += if (item.isText) item.text.toByteArray(Charsets.UTF_8).size.toLong() else maxOf(item.size, 0L)
            }
            var sent = 0L
            var lastPct = -1
            val buf = ByteArray(65536)
            for (item in items) {
                if (item.isText) {
                    val bytes = item.text.toByteArray(Charsets.UTF_8)
                    out.writeByte(1)
                    out.writeUTF("")
                    out.writeLong(bytes.size.toLong())
                    out.write(bytes)
                    sent += bytes.size.toLong()
                } else {
                    val src = openSource(item)
                    try {
                        out.writeByte(0)
                        out.writeUTF(item.name)
                        out.writeLong(src.size)
                        var left = src.size
                        while (left > 0L) {
                            val want = minOf(buf.size.toLong(), left).toInt()
                            val n = src.stream.read(buf, 0, want)
                            if (n < 0) throw IOException("source ended early")
                            out.write(buf, 0, n)
                            left -= n.toLong()
                            sent += n.toLong()
                            val pct = if (total > 0L) ((sent * 100L) / total).toInt() else 100
                            if (pct != lastPct) {
                                lastPct = pct
                                status("Sending to " + p.name + ": " + pct.toString() + "%")
                            }
                        }
                    } finally {
                        src.close()
                    }
                }
            }
            out.flush()
            val ack = inp.read()
            if (ack < 0) throw IOException("no confirmation")
            status("Sent " + items.size.toString() + " item(s) to " + p.name + " - done")
            return true
        } catch (e: Exception) {
            lastErr = e.message ?: "error"
            return false
        } finally {
            try {
                s.close()
            } catch (e: Exception) {
            }
        }
    }

    // ---- delivery queue: every copy is kept until the other phone confirms it ----

    private fun enqueue(p: Peer, d: Delivery) {
        val list = pending.getOrPut(p.id) { ArrayList<Delivery>() }
        synchronized(list) {
            list.add(d)
            while (list.size > 20) list.removeAt(0)
        }
        kick(p)
    }

    fun kick(p: Peer) {
        if (!running) return
        val list = pending[p.id] ?: return
        val has = synchronized(list) { list.isNotEmpty() }
        if (!has) return
        if (p.sending.compareAndSet(false, true)) {
            pool.execute { drain(p) }
        }
    }

    private fun kickAll() {
        for (p in peers.values) kick(p)
    }

    private fun drain(p: Peer) {
        try {
            while (running) {
                val list = pending[p.id] ?: break
                val d: Delivery = synchronized(list) { if (list.isEmpty()) null else list[0] } ?: break
                if (System.currentTimeMillis() - d.created > 300000L) {
                    synchronized(list) {
                        if (list.isNotEmpty() && list[0] === d) list.removeAt(0)
                    }
                    continue
                }
                var ok = false
                var attempt = 0
                while (attempt < 3 && !ok) {
                    ok = sendOnce(p, d)
                    if (!ok) {
                        attempt += 1
                        try {
                            Thread.sleep(500)
                        } catch (e: InterruptedException) {
                        }
                    }
                }
                if (ok) {
                    synchronized(list) {
                        if (list.isNotEmpty() && list[0] === d) list.removeAt(0)
                    }
                } else {
                    if (p.online()) status(p.name + " not reachable (" + lastErr + ") - will retry automatically")
                    break
                }
            }
        } finally {
            p.sending.set(false)
        }
    }

    fun removeStaged(id: String) {
        var idx = -1
        for (k in 0 until staged.size) {
            if (staged[k].id == id) idx = k
        }
        if (idx >= 0) {
            staged.removeAt(idx)
            saveStaged()
            changed()
        }
    }

    fun clearAll() {
        staged.clear()
        for (b in inbox) {
            try {
                File(inboxDir, b.id).deleteRecursively()
            } catch (e: Exception) {
            }
        }
        inbox.clear()
        saveStaged()
        saveInbox()
        changed()
        status("Cleared.")
    }

    // ---- pasting ----

    private fun maxNumber(tree: Uri): Long {
        var best = 0L
        try {
            val children = DocumentsContract.buildChildDocumentsUriUsingTree(tree, DocumentsContract.getTreeDocumentId(tree))
            val cur = ctx.contentResolver.query(children, arrayOf(DocumentsContract.Document.COLUMN_DISPLAY_NAME), null, null, null)
            if (cur != null) {
                cur.use { c ->
                    while (c.moveToNext()) {
                        val nm = c.getString(0)
                        if (nm != null) {
                            val dot = nm.lastIndexOf('.')
                            val base = if (dot > 0) nm.substring(0, dot) else nm
                            val v = base.toLongOrNull()
                            if (v != null && v > best) best = v
                        }
                    }
                }
            }
        } catch (e: Exception) {
        }
        return best
    }

    fun pasteBatch(b: Batch, tree: Uri?) {
        pool.execute {
            try {
                val texts = ArrayList<String>()
                var savedCount = 0
                var next = if (tree != null) maxNumber(tree) + 1L else 1L
                val parent: Uri? = if (tree != null) DocumentsContract.buildDocumentUriUsingTree(tree, DocumentsContract.getTreeDocumentId(tree)) else null
                val buf = ByteArray(65536)
                var totalFiles = 0
                for (it2 in b.items) {
                    if (!it2.isText) totalFiles++
                }
                for (item in b.items) {
                    if (item.isText) {
                        val f = File(item.path)
                        if (f.exists() && f.length() <= 2000000L) texts.add(String(f.readBytes(), Charsets.UTF_8))
                    } else {
                        if (parent == null) continue
                        val dot = item.name.lastIndexOf('.')
                        val ext = if (dot >= 0 && dot < item.name.length - 1) item.name.substring(dot + 1) else ""
                        var mime: String? = null
                        if (ext.isNotEmpty()) mime = MimeTypeMap.getSingleton().getMimeTypeFromExtension(ext.lowercase())
                        val mimeFinal: String = mime ?: "application/octet-stream"
                        val display = if (ext.isNotEmpty()) next.toString() + "." + ext else next.toString()
                        val doc = DocumentsContract.createDocument(ctx.contentResolver, parent, mimeFinal, display)
                            ?: throw IOException("Cannot create file in folder")
                        val os = ctx.contentResolver.openOutputStream(doc) ?: throw IOException("Cannot write file")
                        FileInputStream(File(item.path)).use { ins ->
                            os.use { o ->
                                while (true) {
                                    val n = ins.read(buf)
                                    if (n < 0) break
                                    o.write(buf, 0, n)
                                }
                            }
                        }
                        next++
                        savedCount++
                        status("Pasting " + savedCount.toString() + "/" + totalFiles.toString() + " ...")
                    }
                }
                val joined = texts.joinToString("\n")
                val msg = "Pasted " + savedCount.toString() + " file(s)" + (if (texts.isNotEmpty()) " + text (now in your clipboard)" else "") + "."
                handler.post {
                    if (joined.isNotEmpty()) setClipboardText(joined)
                }
                status(msg)
            } catch (e: Exception) {
                status("Paste failed: " + e.message)
            }
        }
    }

    // ---- remembered devices (kept for 30 days, never need to be picked again) ----

    fun savePeers() {
        try {
            val arr = JSONArray()
            for (p in peers.values) {
                val o = JSONObject()
                o.put("id", p.id)
                o.put("n", p.name)
                o.put("ip", p.ip)
                o.put("sel", p.selected)
                o.put("t", p.everSeen)
                arr.put(o)
            }
            prefs.edit().putString("peers", arr.toString()).apply()
        } catch (e: Exception) {
        }
    }

    private fun loadPeers() {
        try {
            val s = prefs.getString("peers", null) ?: return
            val a = JSONArray(s)
            val now = System.currentTimeMillis()
            for (k in 0 until a.length()) {
                val o = a.getJSONObject(k)
                val t = o.optLong("t", 0L)
                if (now - t > 30L * 24L * 3600L * 1000L) continue
                val p = Peer(o.getString("id"), o.getString("n"), o.getString("ip"))
                p.selected = o.optBoolean("sel", true)
                p.everSeen = t
                p.lastSeen = 0L
                peers[p.id] = p
            }
            // remove leftovers: this phone itself, and the same device remembered several times
            val sorted = ArrayList<Peer>(peers.values)
            sorted.sortByDescending { it.everSeen }
            val seenIp = HashSet<String>()
            val seenName = HashSet<String>()
            for (p in sorted) {
                if (isLocalIp(p.ip) || !seenIp.add(p.ip) || !seenName.add(p.name)) peers.remove(p.id)
            }
        } catch (e: Exception) {
        }
    }

    // ---- persistence ----

    fun saveStaged() {
        try {
            val arr = JSONArray()
            for (s in staged) {
                val o = JSONObject()
                o.put("id", s.id)
                o.put("t", s.isText)
                o.put("n", s.name)
                o.put("u", s.uriStr)
                o.put("x", s.text)
                o.put("s", s.size)
                arr.put(o)
            }
            prefs.edit().putString("staged", arr.toString()).apply()
        } catch (e: Exception) {
        }
    }

    fun saveInbox() {
        try {
            val arr = JSONArray()
            for (b in inbox) {
                val o = JSONObject()
                o.put("id", b.id)
                o.put("from", b.from)
                o.put("time", b.time)
                val ia = JSONArray()
                for (i in b.items) {
                    val io = JSONObject()
                    io.put("t", i.isText)
                    io.put("n", i.name)
                    io.put("p", i.path)
                    io.put("s", i.size)
                    ia.put(io)
                }
                o.put("items", ia)
                arr.put(o)
            }
            prefs.edit().putString("inbox", arr.toString()).apply()
        } catch (e: Exception) {
        }
    }

    fun saveAll() {
        saveStaged()
        saveInbox()
    }

    private fun loadState() {
        try {
            val s = prefs.getString("staged", null)
            if (s != null) {
                val a = JSONArray(s)
                for (k in 0 until a.length()) {
                    val o = a.getJSONObject(k)
                    staged.add(
                        OutItem(
                            o.getString("id"), o.getBoolean("t"), o.getString("n"),
                            o.getString("u"), o.getString("x"), o.getLong("s")
                        )
                    )
                }
            }
        } catch (e: Exception) {
        }
        try {
            val s = prefs.getString("inbox", null)
            if (s != null) {
                val a = JSONArray(s)
                for (k in 0 until a.length()) {
                    val o = a.getJSONObject(k)
                    val ia = o.getJSONArray("items")
                    val items = ArrayList<InItem>()
                    var ok = true
                    for (m in 0 until ia.length()) {
                        val io = ia.getJSONObject(m)
                        val path = io.getString("p")
                        if (!File(path).exists()) ok = false
                        items.add(InItem(io.getBoolean("t"), io.getString("n"), path, io.getLong("s")))
                    }
                    if (ok && items.isNotEmpty()) {
                        inbox.add(Batch(o.getString("id"), o.getString("from"), o.getLong("time"), items))
                    }
                }
            }
        } catch (e: Exception) {
        }
    }
}

// ───────────────────────── file provider (lets other apps paste received files) ─────────────────────────

class ClipProvider : ContentProvider() {
    override fun onCreate(): Boolean = true

    private fun fileFor(uri: Uri): File? {
        val c = context ?: return null
        val segs = uri.pathSegments
        if (segs.size < 3) return null
        val batch = segs[0]
        val idx = segs[1]
        if (!batch.matches(Regex("[0-9_]+"))) return null
        if (!idx.matches(Regex("[0-9]+"))) return null
        val f = File(File(File(c.filesDir, "inbox"), batch), idx + ".dat")
        return if (f.exists()) f else null
    }

    override fun query(
        uri: Uri,
        projection: Array<out String>?,
        selection: String?,
        selectionArgs: Array<out String>?,
        sortOrder: String?
    ): Cursor? {
        val f = fileFor(uri) ?: return null
        val name = uri.lastPathSegment ?: "file"
        val cols: Array<String> = if (projection != null) {
            Array(projection.size) { k -> projection[k] }
        } else {
            arrayOf(OpenableColumns.DISPLAY_NAME, OpenableColumns.SIZE)
        }
        val cur = MatrixCursor(cols)
        val row = arrayOfNulls<Any>(cols.size)
        for (k in cols.indices) {
            if (cols[k] == OpenableColumns.DISPLAY_NAME) row[k] = name
            else if (cols[k] == OpenableColumns.SIZE) row[k] = f.length()
        }
        cur.addRow(row)
        return cur
    }

    override fun getType(uri: Uri): String? {
        val name = uri.lastPathSegment ?: return "application/octet-stream"
        return mimeForName(name)
    }

    override fun openFile(uri: Uri, mode: String): ParcelFileDescriptor? {
        val f = fileFor(uri) ?: throw FileNotFoundException("not found")
        return ParcelFileDescriptor.open(f, ParcelFileDescriptor.MODE_READ_ONLY)
    }

    override fun insert(uri: Uri, values: ContentValues?): Uri? = null

    override fun delete(uri: Uri, selection: String?, selectionArgs: Array<out String>?): Int = 0

    override fun update(uri: Uri, values: ContentValues?, selection: String?, selectionArgs: Array<out String>?): Int = 0
}

// ───────────────────────── auto-detect copy (accessibility) ─────────────────────────

// Invisible screen that appears for a split second so Android lets us read the clipboard.
class ClipGrabActivity : Activity() {
    @Suppress("DEPRECATION")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        try {
            overridePendingTransition(0, 0)
        } catch (e: Exception) {
        }
    }

    @Suppress("DEPRECATION")
    override fun finish() {
        super.finish()
        try {
            overridePendingTransition(0, 0)
        } catch (e: Exception) {
        }
    }

    private var done = false
    private var tries = 0
    private val h = Handler(Looper.getMainLooper())

    private fun attempt() {
        if (done) return
        var r = 0
        try {
            val core = CoreHolder.get(applicationContext)
            core.start()
            r = core.sendCurrentClipboard(this)
        } catch (e: Exception) {
        }
        tries += 1
        if (r != 0 || tries >= 6) {
            done = true
            finish()
        } else {
            h.postDelayed({ attempt() }, 120)
        }
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus && tries == 0) {
            attempt()
        }
    }

    override fun onDestroy() {
        done = true
        super.onDestroy()
    }
}

class ClipAccessService : AccessibilityService() {
    private val handler = Handler(Looper.getMainLooper())
    private var lastTrigger = 0L
    private val copyWord = Regex("\\b(copy|cut)\\b")
    private val clipListener = ClipboardManager.OnPrimaryClipChangedListener {
        try {
            val core = CoreHolder.get(applicationContext)
            if (System.currentTimeMillis() - core.ownSetAt >= 1200L) trigger()
        } catch (e: Exception) {
        }
    }

    override fun onServiceConnected() {
        super.onServiceConnected()
        // Nothing here may ever throw: a crash would make Android switch the service off again.
        try {
            CoreHolder.get(applicationContext).prefs.edit().putLong("svc_conn", System.currentTimeMillis()).apply()
        } catch (t: Throwable) {
        }
        registerFlasher()
        handler.post {
            try {
                CoreHolder.get(applicationContext).start()
            } catch (t: Throwable) {
            }
            try {
                val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                cm.removePrimaryClipChangedListener(clipListener)
                cm.addPrimaryClipChangedListener(clipListener)
            } catch (t: Throwable) {
            }
        }
    }

    override fun onDestroy() {
        try {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            cm.removePrimaryClipChangedListener(clipListener)
        } catch (e: Exception) {
        }
        try {
            CoreHolder.get(applicationContext).flasher = null
        } catch (t: Throwable) {
        }
        super.onDestroy()
    }

    private val copiedWord = Regex("\\bcopied\\b")

    private fun strongMode(): Boolean {
        return try {
            CoreHolder.get(applicationContext).prefs.getBoolean("aggr2", true)
        } catch (e: Exception) {
            true
        }
    }

    private fun shortText(n: AccessibilityNodeInfo, sb: StringBuilder) {
        val cd = n.contentDescription
        if (cd != null && cd.length < 40) sb.append(cd.toString()).append(' ')
        val tx = n.text
        if (tx != null && tx.length < 40) sb.append(tx.toString()).append(' ')
        val id = n.viewIdResourceName
        if (id != null) sb.append(id).append(' ')
    }

    // Looks at the tapped element, its children and its parents for the word "copy".
    private fun nodeSaysCopy(n: AccessibilityNodeInfo?): Boolean {
        if (n == null) return false
        try {
            val sb = StringBuilder()
            shortText(n, sb)
            var par: AccessibilityNodeInfo? = n.parent
            var up = 0
            while (par != null && up < 3) {
                shortText(par, sb)
                par = par.parent
                up += 1
            }
            var k = 0
            while (k < n.childCount && k < 8) {
                val c = n.getChild(k)
                if (c != null) {
                    shortText(c, sb)
                    var g = 0
                    while (g < c.childCount && g < 4) {
                        val gc = c.getChild(g)
                        if (gc != null) shortText(gc, sb)
                        g += 1
                    }
                }
                k += 1
            }
            return copyWord.containsMatchIn(sb.toString().lowercase())
        } catch (e: Exception) {
            return false
        }
    }

    private fun eventText(e: AccessibilityEvent): String {
        val sb = StringBuilder()
        val cd = e.contentDescription
        if (cd != null) sb.append(cd.toString()).append(' ')
        for (t in e.text) {
            if (t != null) sb.append(t.toString()).append(' ')
        }
        return sb.toString().lowercase()
    }

    override fun onAccessibilityEvent(event: AccessibilityEvent?) {
        try {
            handleEvent(event)
        } catch (t: Throwable) {
        }
    }

    private fun handleEvent(event: AccessibilityEvent?) {
        if (event == null) return
        val pkg = event.packageName
        if (pkg != null && pkg.toString() == packageName) return
        when (event.eventType) {
            AccessibilityEvent.TYPE_VIEW_CLICKED -> {
                val copyLike = looksLikeCopy(event) || nodeSaysCopy(event.source)
                if (copyLike || strongMode()) trigger(copyLike)
            }
            AccessibilityEvent.TYPE_NOTIFICATION_STATE_CHANGED,
            AccessibilityEvent.TYPE_WINDOW_STATE_CHANGED,
            AccessibilityEvent.TYPE_WINDOW_CONTENT_CHANGED -> {
                val t = eventText(event)
                if (t.length < 120 && copiedWord.containsMatchIn(t)) trigger(true)
            }
        }
    }

    // Ctrl+C / Ctrl+X (or Meta+C / Meta+X) on an external keyboard
    override fun onKeyEvent(event: KeyEvent?): Boolean {
        if (event != null && event.action == KeyEvent.ACTION_DOWN && event.repeatCount == 0 &&
            (event.isCtrlPressed || event.isMetaPressed) &&
            (event.keyCode == KeyEvent.KEYCODE_C || event.keyCode == KeyEvent.KEYCODE_X)
        ) {
            trigger(true)
        }
        return false
    }

    private var triggerScheduled = false
    private var wantActivity = false

    // Fast copies are never dropped: while a check is waiting, a new copy simply joins it,
    // and a copy that arrives during a running check makes it run once more.
    private fun trigger(copyLike: Boolean = false) {
        try {
            if (!CoreHolder.get(applicationContext).enabled()) return
        } catch (e: Exception) {
        }
        if (copyLike) wantActivity = true
        if (grabBusy) {
            rerun = true
            return
        }
        if (triggerScheduled) return
        triggerScheduled = true
        handler.postDelayed({
            triggerScheduled = false
            val act = wantActivity
            wantActivity = false
            try {
                grab(act)
            } catch (t: Throwable) {
                grabBusy = false
            }
        }, 70)
    }

    override fun onInterrupt() {
    }

    private fun looksLikeCopy(e: AccessibilityEvent): Boolean {
        val sb = StringBuilder()
        val cd = e.contentDescription
        if (cd != null) sb.append(cd.toString()).append(' ')
        for (t in e.text) {
            if (t != null) sb.append(t.toString()).append(' ')
        }
        return copyWord.containsMatchIn(sb.toString().lowercase())
    }

    private var overlay: View? = null
    private var overlayDone = false
    private var overlayTries = 0
    private var grabBusy = false
    private var rerun = false
    private var grabSeq = 0
    private var grabCopyLike = false

    private fun removeOverlay() {
        val v = overlay
        overlay = null
        if (v != null) {
            try {
                (getSystemService(Context.WINDOW_SERVICE) as WindowManager).removeView(v)
            } catch (e: Exception) {
            }
        }
    }

    private fun finishGrab() {
        grabBusy = false
        if (rerun) {
            rerun = false
            trigger(false)
        }
    }

    private fun launchGrabActivity() {
        try {
            val i = Intent(this, ClipGrabActivity::class.java)
            i.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK or Intent.FLAG_ACTIVITY_NO_ANIMATION)
            startActivity(i)
        } catch (e: Exception) {
        }
    }

    // Reads the clipboard while our invisible 1-pixel window holds focus (Android only allows reading then).
    private fun overlayAttempt(seq: Int) {
        if (overlayDone || seq != grabSeq) return
        var r = 0
        try {
            r = CoreHolder.get(applicationContext).sendCurrentClipboard(this)
        } catch (e: Exception) {
        }
        overlayTries += 1
        if (r != 0) {
            overlayDone = true
            removeOverlay()
            finishGrab()
        } else if (overlayTries >= 5) {
            overlayDone = true
            removeOverlay()
            // Fallback: a transparent screen that really has focus. Only used for taps that look like a copy,
            // so ordinary taps never interrupt what you are doing.
            if (grabCopyLike) launchGrabActivity()
            finishGrab()
        } else {
            handler.postDelayed({ overlayAttempt(seq) }, 50)
        }
    }

    private fun grab(copyLike: Boolean) {
        var r = 0
        try {
            r = CoreHolder.get(applicationContext).sendCurrentClipboard(this)
        } catch (e: Exception) {
        }
        if (r != 0) return
        grabBusy = true
        grabCopyLike = copyLike
        grabSeq += 1
        val seq = grabSeq
        removeOverlay()
        overlayDone = false
        overlayTries = 0
        var added = false
        try {
            val wm = getSystemService(Context.WINDOW_SERVICE) as WindowManager
            val me = this
            val v = object : View(me) {
                override fun onWindowFocusChanged(hasFocus: Boolean) {
                    super.onWindowFocusChanged(hasFocus)
                    if (hasFocus && overlayTries == 0 && !overlayDone && seq == grabSeq) {
                        overlayAttempt(seq)
                    }
                }
            }
            val lp = WindowManager.LayoutParams(
                1,
                1,
                WindowManager.LayoutParams.TYPE_ACCESSIBILITY_OVERLAY,
                WindowManager.LayoutParams.FLAG_NOT_TOUCHABLE or
                    WindowManager.LayoutParams.FLAG_ALT_FOCUSABLE_IM or
                    WindowManager.LayoutParams.FLAG_LAYOUT_NO_LIMITS,
                PixelFormat.TRANSLUCENT
            )
            lp.gravity = Gravity.TOP or Gravity.START
            wm.addView(v, lp)
            overlay = v
            added = true
        } catch (e: Exception) {
            added = false
        }
        if (!added) {
            if (copyLike) launchGrabActivity()
            finishGrab()
            return
        }
        // If the overlay never receives focus, use the invisible activity (copy-like taps only).
        handler.postDelayed({
            if (seq == grabSeq && overlay != null && !overlayDone && overlayTries == 0) {
                overlayDone = true
                removeOverlay()
                if (grabCopyLike) launchGrabActivity()
                finishGrab()
            }
        }, 350)
        // Safety: never stay busy.
        handler.postDelayed({
            if (seq == grabSeq && grabBusy) {
                overlayDone = true
                removeOverlay()
                finishGrab()
            }
        }, 1500)
    }

    // ---- the 0.2 second "Copied" label ----

    private var flashView: TextView? = null
    private val flashOff = Runnable { removeFlash() }

    private fun removeFlash() {
        val v = flashView
        flashView = null
        if (v != null) {
            try {
                (getSystemService(Context.WINDOW_SERVICE) as WindowManager).removeView(v)
            } catch (e: Exception) {
            }
        }
    }

    private fun showFlash(msg: String) {
        try {
            handler.removeCallbacks(flashOff)
            removeFlash()
            val wm = getSystemService(Context.WINDOW_SERVICE) as WindowManager
            val tv = TextView(this)
            tv.text = msg
            tv.setTextColor(Color.WHITE)
            tv.textSize = 16f
            tv.setTypeface(null, Typeface.BOLD)
            tv.setPadding(48, 24, 48, 24)
            val bg = GradientDrawable()
            bg.setColor(Color.argb(235, 30, 30, 30))
            bg.cornerRadius = 80f
            tv.background = bg
            val lp = WindowManager.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                WindowManager.LayoutParams.TYPE_ACCESSIBILITY_OVERLAY,
                WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE or
                    WindowManager.LayoutParams.FLAG_NOT_TOUCHABLE or
                    WindowManager.LayoutParams.FLAG_LAYOUT_NO_LIMITS,
                PixelFormat.TRANSLUCENT
            )
            lp.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            lp.y = 220
            wm.addView(tv, lp)
            flashView = tv
            handler.postDelayed(flashOff, 200)
        } catch (e: Exception) {
            try {
                Toast.makeText(applicationContext, msg, Toast.LENGTH_SHORT).show()
            } catch (e2: Exception) {
            }
        }
    }

    fun registerFlasher() {
        try {
            CoreHolder.get(applicationContext).flasher = { m -> handler.post { showFlash(m) } }
        } catch (t: Throwable) {
        }
    }
}

// Keeps the process (and therefore the Accessibility service) alive if a background thread fails.
class App : android.app.Application() {
    override fun onCreate() {
        super.onCreate()
        val old = Thread.getDefaultUncaughtExceptionHandler()
        Thread.setDefaultUncaughtExceptionHandler { t, e ->
            if (t === Looper.getMainLooper().thread) {
                old?.uncaughtException(t, e)
            }
        }
    }
}

object CoreHolder {
    @Volatile var core: Core? = null

    @Synchronized
    fun get(ctx: Context): Core {
        val c = core
        if (c != null) return c
        val n = Core(ctx.applicationContext)
        core = n
        return n
    }
}

// ───────────────────────── keep-alive service ─────────────────────────

class KeepAliveService : Service() {
    private val h = Handler(Looper.getMainLooper())
    private var root: LinearLayout? = null
    private var hd: TextView? = null
    private var panel: LinearLayout? = null
    private var info: TextView? = null
    private var lp: WindowManager.LayoutParams? = null
    private var tickOn = false
    private var dragSx = 0
    private var dragSy = 0
    private var dragTx = 0f
    private var dragTy = 0f
    private var dragMoved = false

    override fun onBind(intent: Intent?): IBinder? = null

    private fun dp(v: Int): Int = (v * resources.displayMetrics.density).toInt()

    private val tick = object : Runnable {
        override fun run() {
            try {
                val core = CoreHolder.get(applicationContext)
                if (core.enabled()) {
                    if (root == null) showBubble()
                    updateBubble(core)
                }
            } catch (t: Throwable) {
            }
            h.postDelayed(this, 2000)
        }
    }

    private fun updateBubble(core: Core) {
        var n = 0
        for (p in core.peers.values) {
            if (p.online()) n++
        }
        info?.text = if (n == 0) "No device online" else n.toString() + " device(s) online"
        val bg = GradientDrawable()
        bg.shape = GradientDrawable.OVAL
        bg.setColor(if (n > 0) Color.rgb(46, 125, 50) else Color.rgb(230, 126, 0))
        hd?.background = bg
    }

    private fun menuItem(text: String, color: Int, action: () -> Unit): TextView {
        val t = TextView(this)
        t.text = text
        t.setTextColor(color)
        t.textSize = 16f
        t.setTypeface(null, Typeface.BOLD)
        t.setPadding(0, dp(12), dp(24), dp(12))
        t.setOnClickListener {
            try {
                action()
            } catch (e: Exception) {
            }
        }
        return t
    }

    private fun startScreen(cls: Class<*>) {
        try {
            val i = Intent(this, cls)
            i.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK or Intent.FLAG_ACTIVITY_NO_ANIMATION)
            startActivity(i)
        } catch (e: Exception) {
        }
    }

    private fun togglePanel() {
        val p = panel ?: return
        val l = lp ?: return
        val r = root ?: return
        if (p.visibility == View.GONE) {
            val maxY = resources.displayMetrics.heightPixels - dp(260)
            if (l.y > maxY) l.y = if (maxY > 0) maxY else 0
            p.visibility = View.VISIBLE
        } else {
            p.visibility = View.GONE
        }
        try {
            (getSystemService(Context.WINDOW_SERVICE) as WindowManager).updateViewLayout(r, l)
        } catch (e: Exception) {
        }
    }

    // The floating bubble: always on top of every app until you press Close.
    private fun showBubble() {
        if (root != null) return
        if (!Settings.canDrawOverlays(this)) return
        try {
            val wm = getSystemService(Context.WINDOW_SERVICE) as WindowManager
            val core = CoreHolder.get(applicationContext)
            val r = LinearLayout(this)
            r.orientation = LinearLayout.VERTICAL

            val head = TextView(this)
            head.text = "LC"
            head.setTextColor(Color.WHITE)
            head.textSize = 15f
            head.setTypeface(null, Typeface.BOLD)
            head.gravity = Gravity.CENTER
            r.addView(head, LinearLayout.LayoutParams(dp(52), dp(52)))

            val p = LinearLayout(this)
            p.orientation = LinearLayout.VERTICAL
            val pbg = GradientDrawable()
            pbg.setColor(Color.argb(240, 30, 30, 30))
            pbg.cornerRadius = dp(14).toFloat()
            p.background = pbg
            p.setPadding(dp(14), dp(10), dp(14), dp(6))
            p.visibility = View.GONE
            val inf = TextView(this)
            inf.setTextColor(Color.LTGRAY)
            inf.textSize = 12f
            p.addView(inf)
            p.addView(menuItem("Send clipboard now", Color.WHITE) {
                togglePanel()
                startScreen(ClipGrabActivity::class.java)
            })
            p.addView(menuItem("Open app", Color.WHITE) {
                togglePanel()
                startScreen(MainActivity::class.java)
            })
            p.addView(menuItem("Close  \u2715", Color.rgb(255, 120, 120)) {
                removeBubble()
                CoreHolder.get(applicationContext).setEnabled(false)
                Toast.makeText(applicationContext, "LAN Clipboard closed", Toast.LENGTH_SHORT).show()
            })
            r.addView(p, LinearLayout.LayoutParams(ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT))

            val l = WindowManager.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY,
                WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE or WindowManager.LayoutParams.FLAG_LAYOUT_NO_LIMITS,
                PixelFormat.TRANSLUCENT
            )
            l.gravity = Gravity.TOP or Gravity.START
            val dm = resources.displayMetrics
            var x = core.prefs.getInt("bx", dp(6))
            var y = core.prefs.getInt("by", dp(220))
            if (x < 0 || x > dm.widthPixels - dp(60)) x = dp(6)
            if (y < 0 || y > dm.heightPixels - dp(120)) y = dp(220)
            l.x = x
            l.y = y

            head.setOnTouchListener { _, e ->
                when (e.action) {
                    MotionEvent.ACTION_DOWN -> {
                        dragSx = l.x
                        dragSy = l.y
                        dragTx = e.rawX
                        dragTy = e.rawY
                        dragMoved = false
                        true
                    }
                    MotionEvent.ACTION_MOVE -> {
                        val dx = e.rawX - dragTx
                        val dy = e.rawY - dragTy
                        if (Math.abs(dx) > dp(6) || Math.abs(dy) > dp(6)) dragMoved = true
                        if (dragMoved) {
                            l.x = dragSx + dx.toInt()
                            l.y = dragSy + dy.toInt()
                            try {
                                wm.updateViewLayout(r, l)
                            } catch (ex: Exception) {
                            }
                        }
                        true
                    }
                    MotionEvent.ACTION_UP -> {
                        if (!dragMoved) {
                            togglePanel()
                        } else {
                            try {
                                core.prefs.edit().putInt("bx", l.x).putInt("by", l.y).apply()
                            } catch (ex: Exception) {
                            }
                        }
                        true
                    }
                    else -> false
                }
            }

            wm.addView(r, l)
            root = r
            hd = head
            panel = p
            info = inf
            lp = l
            updateBubble(core)
        } catch (e: Exception) {
            root = null
        }
    }

    private fun removeBubble() {
        val r = root
        root = null
        hd = null
        panel = null
        info = null
        lp = null
        if (r != null) {
            try {
                (getSystemService(Context.WINDOW_SERVICE) as WindowManager).removeView(r)
            } catch (e: Exception) {
            }
        }
    }

    override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
        try {
            val nm = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager
            val ch = NotificationChannel("lanclip", "LAN Clipboard", NotificationManager.IMPORTANCE_LOW)
            nm.createNotificationChannel(ch)
            val pi = PendingIntent.getActivity(
                this, 0, Intent(this, MainActivity::class.java), PendingIntent.FLAG_IMMUTABLE
            )
            val pg = PendingIntent.getActivity(
                this, 1, Intent(this, ClipGrabActivity::class.java), PendingIntent.FLAG_IMMUTABLE
            )
            val n = Notification.Builder(this, "lanclip")
                .setContentTitle("LAN Clipboard is running")
                .setContentText("Ready to copy & paste between your devices")
                .setSmallIcon(android.R.drawable.stat_notify_sync)
                .setContentIntent(pi)
                .addAction(android.R.drawable.ic_menu_send, "Send clipboard now", pg)
                .build()
            startForeground(1, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_DATA_SYNC)
        } catch (e: Exception) {
        }
        if (!CoreHolder.get(applicationContext).enabled()) {
            removeBubble()
            try {
                stopForeground(true)
            } catch (e: Exception) {
            }
            stopSelf()
            return START_NOT_STICKY
        }
        CoreHolder.get(applicationContext).start()
        if (!tickOn) {
            tickOn = true
            h.post(tick)
        }
        return START_STICKY
    }

    override fun onDestroy() {
        tickOn = false
        h.removeCallbacks(tick)
        removeBubble()
        super.onDestroy()
    }
}


// ───────────────────────── activity / UI ─────────────────────────

class MainActivity : Activity() {
    private lateinit var core: Core
    private lateinit var statusView: TextView
    private lateinit var titleView: TextView
    private lateinit var onoffBtn: Button
    private lateinit var listView: ListView
    private lateinit var detectBtn: Button
    private lateinit var autoBtn: Button
    private val rows = ArrayList<Row>()
    private val adapter = RowAdapter()
    private var pendingPasteId: String? = null
    private var lastSig = ""
    private val REQ_FILES = 11
    private val REQ_FOLDER = 12
    private val REQ_SAVE_TEXTS = 13
    private val clipListener = ClipboardManager.OnPrimaryClipChangedListener {
        try {
            core.sendCurrentClipboard(this)
        } catch (e: Exception) {
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        core = CoreHolder.get(applicationContext)
        buildUi()
        core.onChange = { refresh() }
        core.statusListener = { msg -> statusView.text = msg }
        statusView.text = core.lastStatus
        core.start()
        handleShare(intent)
        Handler(Looper.getMainLooper()).postDelayed({ askBatteryExemption(this, core.prefs) }, 2500)
        try {
            if (core.enabled()) startForegroundService(Intent(this, KeepAliveService::class.java))
        } catch (e: Exception) {
        }
        try {
            if (Build.VERSION.SDK_INT >= 33) {
                requestPermissions(arrayOf("android.permission.POST_NOTIFICATIONS"), 1)
            }
        } catch (e: Exception) {
        }
        refresh()
    }

    override fun onNewIntent(intent: Intent?) {
        super.onNewIntent(intent)
        handleShare(intent)
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) {
            try {
                core.sendCurrentClipboard(this)
            } catch (e: Exception) {
            }
        }
    }

    override fun onResume() {
        super.onResume()
        try {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            cm.removePrimaryClipChangedListener(clipListener)
            cm.addPrimaryClipChangedListener(clipListener)
        } catch (e: Exception) {
        }
        core.onChange = { refresh() }
        core.statusListener = { msg -> statusView.text = msg }
        statusView.text = core.lastStatus
        refresh()
    }

    override fun onPause() {
        super.onPause()
        try {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            cm.removePrimaryClipChangedListener(clipListener)
        } catch (e: Exception) {
        }
        core.saveAll()
    }

    override fun onDestroy() {
        super.onDestroy()
        core.onChange = null
        core.statusListener = null
    }

    private fun dp(v: Int): Int = (v * resources.displayMetrics.density + 0.5f).toInt()

    private fun toast(m: String) {
        Toast.makeText(this, m, Toast.LENGTH_SHORT).show()
    }

    private fun mkBtn(label: String, action: () -> Unit): Button {
        val b = Button(this)
        b.text = label
        b.isAllCaps = false
        b.textSize = 13f
        b.setTextColor(Color.WHITE)
        b.isFocusable = false
        b.isFocusableInTouchMode = false
        val bg = GradientDrawable()
        bg.setColor(Color.parseColor("#2D5BD1"))
        bg.cornerRadius = dp(10).toFloat()
        b.background = RippleDrawable(ColorStateList.valueOf(Color.argb(90, 255, 255, 255)), bg, null)
        b.setOnClickListener { action() }
        val lp = LinearLayout.LayoutParams(0, dp(52), 1f)
        lp.setMargins(dp(3), dp(3), dp(3), dp(3))
        b.layoutParams = lp
        return b
    }

    private fun buildUi() {
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setBackgroundColor(Color.parseColor("#121212"))
        root.setPadding(dp(6), dp(10), dp(6), dp(6))

        titleView = TextView(this)
        titleView.textSize = 17f
        titleView.setTextColor(Color.WHITE)
        titleView.setTypeface(null, Typeface.BOLD)
        titleView.setPadding(dp(6), dp(2), dp(6), dp(4))
        root.addView(titleView, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        onoffBtn = Button(this)
        onoffBtn.isAllCaps = false
        onoffBtn.textSize = 16f
        onoffBtn.setTextColor(Color.WHITE)
        onoffBtn.setTypeface(null, Typeface.BOLD)
        onoffBtn.isFocusable = false
        onoffBtn.isFocusableInTouchMode = false
        onoffBtn.setOnClickListener { toggleOnOff() }
        val lpOnOff = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(56))
        lpOnOff.setMargins(dp(3), dp(3), dp(3), dp(6))
        root.addView(onoffBtn, lpOnOff)
        updateOnOff()

        val row1 = LinearLayout(this)
        row1.orientation = LinearLayout.HORIZONTAL
        row1.addView(mkBtn("Copy Files") { openFiles() })
        row1.addView(mkBtn("Copy Text") { copyTextDialog() })
        row1.addView(mkBtn("Clipboard") { sendClipboard() })
        row1.addView(mkBtn("Resend") { core.resend() })
        root.addView(row1, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        val row2 = LinearLayout(this)
        row2.orientation = LinearLayout.HORIZONTAL
        row2.addView(mkBtn("Copy Last") { copyLatest() })
        row2.addView(mkBtn("Clear") { core.clearAll() })
        row2.addView(mkBtn("Name") { nameDialog() })
        autoBtn = mkBtn("Auto Setup") { openAccessSettings() }
        row2.addView(autoBtn)
        root.addView(row2, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        val row4 = LinearLayout(this)
        row4.orientation = LinearLayout.HORIZONTAL
        row4.addView(mkBtn("Save Texts") { saveTextsDialog() })
        row4.addView(mkBtn("Clear Texts") { clearTextsDialog() })
        root.addView(row4, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        val row3 = LinearLayout(this)
        row3.orientation = LinearLayout.HORIZONTAL
        detectBtn = mkBtn("") { toggleDetect() }
        row3.addView(detectBtn)
        root.addView(row3, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))
        updateDetectLabel()

        statusView = TextView(this)
        statusView.textSize = 13f
        statusView.setTextColor(Color.parseColor("#B0BEC5"))
        statusView.setPadding(dp(8), dp(6), dp(8), dp(6))
        root.addView(statusView, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT))

        listView = ListView(this)
        listView.divider = null
        listView.dividerHeight = 0
        listView.adapter = adapter
        listView.setOnItemClickListener { _, _, pos, _ ->
            if (pos >= 0 && pos < rows.size) {
                val r = rows[pos]
                if (r.kind == 1) {
                    val p = core.peers[r.ref]
                    if (p != null) p.selected = !p.selected
                    core.savePeers()
                    lastSig = ""
                    refresh()
                } else if (r.kind == 2) {
                    core.removeStaged(r.ref)
                } else if (r.kind == 5) {
                    var found: RecentLog? = null
                    for (x in core.recentLog) {
                        if (x.index.toString() == r.ref) found = x
                    }
                    if (found != null) core.copyLogEntry(found.offset, found.len)
                } else if (r.kind == 3) {
                    val bb = core.findBatch(r.ref)
                    if (bb != null) {
                        if (core.putBatchOnClipboard(bb)) {
                            toast("Copied! Now long-press in any app and tap Paste")
                        } else {
                            toast("Could not copy to clipboard")
                        }
                    }
                }
            }
        }
        listView.setOnItemLongClickListener { _, _, pos, _ ->
            if (pos >= 0 && pos < rows.size && rows[pos].kind == 1) {
                val pid = rows[pos].ref
                val p = core.peers[pid]
                if (p != null) {
                    AlertDialog.Builder(this)
                        .setTitle("Forget " + p.name + "?")
                        .setMessage("It is added again automatically when it is seen on the network.")
                        .setPositiveButton("Forget") { _, _ ->
                            core.forgetPeer(pid)
                            lastSig = ""
                            refresh()
                        }
                        .setNegativeButton("Cancel", null)
                        .show()
                }
                true
            } else {
                false
            }
        }
        root.addView(listView, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))

        setContentView(root)
    }

    // ---- list ----

    private fun refresh() {
        titleView.text = "LAN Clipboard  -  " + core.myName + (if (core.enabled()) "" else "  (OFF)")
        updateOnOff()
        autoBtn.text = if (accessibilityOn() && Settings.canDrawOverlays(this)) "Auto: ON" else "Auto Setup"
        val list = ArrayList<Row>()
        list.add(Row(0, "DEVICES (tap = on/off, long-press = forget)", ""))
        val ps = ArrayList<Peer>(core.peers.values)
        ps.sortWith(compareBy<Peer>({ !it.online() }, { it.name }))
        if (ps.isEmpty()) {
            list.add(Row(4, "Searching... open this app on your other devices (same Wi-Fi).", ""))
        }
        for (p in ps) {
            val mark = if (p.selected) "●  " else "○  "
            list.add(Row(1, mark + p.name + "   (" + p.ip + ")  -  " + (if (p.online()) "online" else "not seen"), p.id))
        }
        list.add(Row(0, "COPIED ON THIS DEVICE (tap to remove)", ""))
        if (core.staged.isEmpty()) {
            list.add(Row(4, "Nothing copied yet. Use Copy Files / Copy Text / Clipboard.", ""))
        }
        for (s in core.staged) {
            if (s.isText) {
                var pv = s.text.replace("\n", " ")
                if (pv.length > 60) pv = pv.substring(0, 60) + "..."
                list.add(Row(2, "📝  " + pv, s.id))
            } else {
                val sz = if (s.size >= 0L) fmtSize(s.size) else "?"
                list.add(Row(2, "📄  " + s.name + "  (" + sz + ")", s.id))
            }
        }
        list.add(Row(0, "RECEIVED (tap a row to put it on your clipboard, then Paste anywhere)", ""))
        if (core.inbox.isEmpty()) {
            list.add(Row(4, "Nothing received yet.", ""))
        }
        val df = SimpleDateFormat("HH:mm:ss", Locale.getDefault())
        for (b in core.inbox) {
            var files = 0
            var texts = 0
            var bytes = 0L
            for (i in b.items) {
                if (i.isText) texts++ else files++
                bytes += i.size
            }
            val t = df.format(Date(b.time))
            list.add(Row(3, "⬇  From " + b.from + "  -  " + files.toString() + " file(s), " + texts.toString() + " text  -  " + fmtSize(bytes) + "  -  " + t, b.id))
        }
        val lc = core.logCount
        val recent = core.recentLog
        var head = "TEXT LIST (" + lc.toString() + ")"
        if (core.logLoading) head += " - loading..."
        head += "  -  tap = copy"
        if (lc > recent.size) head += "  -  showing newest " + recent.size.toString()
        list.add(Row(0, head, ""))
        if (lc == 0 && !core.logLoading) {
            list.add(Row(4, "Received texts are added here one after the other.", ""))
        }
        for (rl in recent) {
            list.add(Row(5, (rl.index + 1).toString() + ".  " + rl.preview, rl.index.toString()))
        }
        val sb = StringBuilder()
        for (r in list) {
            sb.append(r.kind).append('|').append(r.text).append('|').append(r.ref).append('\n')
        }
        val sig = sb.toString()
        if (sig == lastSig) return
        lastSig = sig
        rows.clear()
        rows.addAll(list)
        adapter.notifyDataSetChanged()
    }

    inner class RowAdapter : BaseAdapter() {
        override fun getCount(): Int = rows.size
        override fun getItem(position: Int): Any = rows[position]
        override fun getItemId(position: Int): Long = position.toLong()
        override fun getView(position: Int, convertView: View?, parent: ViewGroup?): View {
            val tv: TextView = if (convertView is TextView) convertView else TextView(this@MainActivity)
            val r = rows[position]
            tv.text = r.text
            when (r.kind) {
                0 -> {
                    tv.textSize = 12f
                    tv.setTextColor(Color.parseColor("#8AB4F8"))
                    tv.setTypeface(null, Typeface.BOLD)
                    tv.setBackgroundColor(Color.TRANSPARENT)
                    tv.setPadding(dp(8), dp(14), dp(8), dp(4))
                }
                1 -> {
                    tv.textSize = 16f
                    tv.setTextColor(Color.WHITE)
                    tv.setTypeface(null, Typeface.NORMAL)
                    tv.setBackgroundColor(if (r.text.startsWith("●")) Color.parseColor("#1E3A2A") else Color.parseColor("#222222"))
                    tv.setPadding(dp(12), dp(12), dp(12), dp(12))
                }
                2 -> {
                    tv.textSize = 15f
                    tv.setTextColor(Color.WHITE)
                    tv.setTypeface(null, Typeface.NORMAL)
                    tv.setBackgroundColor(Color.parseColor("#222222"))
                    tv.setPadding(dp(12), dp(10), dp(12), dp(10))
                }
                3 -> {
                    tv.textSize = 15f
                    tv.setTextColor(Color.WHITE)
                    tv.setTypeface(null, Typeface.NORMAL)
                    tv.setBackgroundColor(Color.parseColor("#1C2433"))
                    tv.setPadding(dp(12), dp(14), dp(12), dp(14))
                }
                5 -> {
                    tv.textSize = 15f
                    tv.setTextColor(Color.WHITE)
                    tv.setTypeface(null, Typeface.NORMAL)
                    tv.setBackgroundColor(Color.parseColor("#1F2A1F"))
                    tv.setPadding(dp(12), dp(10), dp(12), dp(10))
                }
                else -> {
                    tv.textSize = 13f
                    tv.setTextColor(Color.parseColor("#9AA0A6"))
                    tv.setTypeface(null, Typeface.NORMAL)
                    tv.setBackgroundColor(Color.TRANSPARENT)
                    tv.setPadding(dp(12), dp(8), dp(12), dp(8))
                }
            }
            return tv
        }
    }

    // ---- actions ----

    private fun openFiles() {
        val i = Intent(Intent.ACTION_OPEN_DOCUMENT)
        i.addCategory(Intent.CATEGORY_OPENABLE)
        i.type = "*/*"
        i.putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true)
        startActivityForResult(i, REQ_FILES)
    }

    private fun pickFolder() {
        val i = Intent(Intent.ACTION_OPEN_DOCUMENT_TREE)
        i.addFlags(
            Intent.FLAG_GRANT_READ_URI_PERMISSION or Intent.FLAG_GRANT_WRITE_URI_PERMISSION or
                Intent.FLAG_GRANT_PERSISTABLE_URI_PERMISSION
        )
        startActivityForResult(i, REQ_FOLDER)
    }

    @Suppress("DEPRECATION")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (resultCode != RESULT_OK || data == null) return
        if (requestCode == REQ_FILES) {
            val uris = ArrayList<Uri>()
            val cd = data.clipData
            if (cd != null) {
                for (k in 0 until cd.itemCount) {
                    val u = cd.getItemAt(k).uri
                    if (u != null) uris.add(u)
                }
            } else {
                val u = data.data
                if (u != null) uris.add(u)
            }
            for (u in uris) {
                try {
                    contentResolver.takePersistableUriPermission(u, Intent.FLAG_GRANT_READ_URI_PERMISSION)
                } catch (e: Exception) {
                }
            }
            core.copyFiles(uris, ArrayList<String>())
        } else if (requestCode == REQ_SAVE_TEXTS) {
            val u = data.data
            if (u != null) {
                toast("Saving in the background...")
                core.saveLogTo(u)
            }
        } else if (requestCode == REQ_FOLDER) {
            val u = data.data
            if (u != null) {
                try {
                    contentResolver.takePersistableUriPermission(
                        u, Intent.FLAG_GRANT_READ_URI_PERMISSION or Intent.FLAG_GRANT_WRITE_URI_PERMISSION
                    )
                } catch (e: Exception) {
                }
                core.setFolder(u.toString())
                core.status("Save folder set.")
                val pid = pendingPasteId
                pendingPasteId = null
                if (pid != null) doPaste(pid)
            }
        }
    }

    private fun readClipText(): String {
        try {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            val clip = cm.primaryClip
            if (clip != null && clip.itemCount > 0) {
                val t = clip.getItemAt(0).coerceToText(this)
                if (t != null) return t.toString()
            }
        } catch (e: Exception) {
        }
        return ""
    }

    private fun copyTextDialog() {
        val et = EditText(this)
        et.setText(readClipText())
        et.minLines = 3
        et.gravity = Gravity.TOP
        AlertDialog.Builder(this)
            .setTitle("Copy text to selected devices")
            .setView(et)
            .setPositiveButton("Copy & Send") { _, _ ->
                val t = et.text.toString()
                if (t.isNotEmpty()) core.copyFiles(ArrayList<Uri>(), listOf(t))
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun sendClipboard() {
        try {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            val clip = cm.primaryClip
            if (clip == null || clip.itemCount == 0) {
                toast("Clipboard is empty")
                return
            }
            val uris = ArrayList<Uri>()
            val texts = ArrayList<String>()
            for (k in 0 until clip.itemCount) {
                val item = clip.getItemAt(k)
                val u = item.uri
                if (u != null && u.scheme == "content") {
                    uris.add(u)
                } else {
                    val t = item.coerceToText(this)
                    if (t != null && t.isNotEmpty()) texts.add(t.toString())
                }
            }
            if (uris.isEmpty() && texts.isEmpty()) {
                toast("Clipboard is empty")
                return
            }
            core.copyFiles(uris, texts)
        } catch (e: Exception) {
            toast("Cannot read clipboard")
        }
    }

    // Opens Android's "save as" screen: you choose the place and type the file name.
    private fun saveTextsDialog() {
        if (core.logLoading) {
            toast("Still loading the text list, try again in a moment")
            return
        }
        if (core.logCount == 0) {
            toast("No texts to save yet")
            return
        }
        val i = Intent(Intent.ACTION_CREATE_DOCUMENT)
        i.addCategory(Intent.CATEGORY_OPENABLE)
        i.type = "text/plain"
        i.putExtra(Intent.EXTRA_TITLE, "clipboard_texts.txt")
        try {
            startActivityForResult(i, REQ_SAVE_TEXTS)
        } catch (e: Exception) {
            toast("Cannot open the save screen")
        }
    }

    private fun clearTextsDialog() {
        if (core.logCount == 0) {
            toast("Text list is already empty")
            return
        }
        AlertDialog.Builder(this)
            .setTitle("Clear all texts?")
            .setMessage("This removes all " + core.logCount.toString() + " text(s) from the list. Use Save Texts first if you want to keep them.")
            .setPositiveButton("Clear") { _, _ ->
                core.clearTextLog()
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun nameDialog() {
        val et = EditText(this)
        et.setText(core.myName)
        AlertDialog.Builder(this)
            .setTitle("This device's name")
            .setView(et)
            .setPositiveButton("Save") { _, _ ->
                val t = et.text.toString().trim()
                if (t.isNotEmpty()) core.setName(t)
            }
            .setNegativeButton("Cancel", null)
            .show()
    }

    private fun updateOnOff() {
        val on = core.enabled()
        onoffBtn.text = if (on) "LAN CLIPBOARD: ON   (tap to turn OFF)" else "LAN CLIPBOARD: OFF   (tap to turn ON)"
        val bg = GradientDrawable()
        bg.setColor(Color.parseColor(if (on) "#2E7D32" else "#C62828"))
        bg.cornerRadius = dp(10).toFloat()
        onoffBtn.background = RippleDrawable(ColorStateList.valueOf(Color.argb(90, 255, 255, 255)), bg, null)
    }

    private fun toggleOnOff() {
        val now = !core.enabled()
        core.setEnabled(now)
        updateOnOff()
        refresh()
        toast(if (now) "ON: copy and paste between your phones is active" else "OFF: nothing will be sent or received")
    }

    private fun updateDetectLabel() {
        val strong = core.prefs.getBoolean("aggr2", true)
        detectBtn.text = if (strong) "Auto-copy detect: ANY TAP (strongest)  - tap to change" else "Auto-copy detect: only Copy buttons  - tap to change"
    }

    private fun toggleDetect() {
        val strong = core.prefs.getBoolean("aggr2", true)
        core.prefs.edit().putBoolean("aggr2", !strong).apply()
        updateDetectLabel()
        toast(if (!strong) "Strongest mode: every tap is checked for a new copy" else "Only taps on Copy buttons are checked")
    }

    private fun accessibilityOn(): Boolean {
        return try {
            val s = Settings.Secure.getString(contentResolver, Settings.Secure.ENABLED_ACCESSIBILITY_SERVICES)
            s != null && s.contains(packageName) && s.contains("ClipAccessService")
        } catch (e: Exception) {
            false
        }
    }

    private fun openAppInfo() {
        try {
            startActivity(Intent(Settings.ACTION_APPLICATION_DETAILS_SETTINGS, Uri.parse("package:" + packageName)))
        } catch (e: Exception) {
            toast("Cannot open settings")
        }
    }

    private fun openAccessSettings() {
        val items = arrayOf(
            (if (Settings.canDrawOverlays(this)) "1.  Display over other apps: ALLOWED" else "1.  Allow 'Display over other apps'  (REQUIRED)"),
            "2.  Allow restricted settings (if Android asks)",
            (if (accessibilityOn()) "3.  Accessibility auto-detect: ON" else "3.  Turn on 'LAN Clipboard auto-detect'"),
            "4.  Battery: allow background running"
        )
        AlertDialog.Builder(this)
            .setTitle("Auto-copy setup (do 1, 2, 3, 4)")
            .setItems(items) { _, which ->
                if (which == 0) {
                    toast("Turn ON 'Allow display over other apps' for LAN Clipboard")
                    try {
                        startActivity(Intent(Settings.ACTION_MANAGE_OVERLAY_PERMISSION, Uri.parse("package:" + packageName)))
                    } catch (e: Exception) {
                        openAppInfo()
                    }
                } else if (which == 1) {
                    toast("Tap the 3 dots (top right) and choose 'Allow restricted settings'. If you do not see it, go to step 3.")
                    openAppInfo()
                } else if (which == 2) {
                    toast("Find 'LAN Clipboard auto-detect' and turn it ON")
                    try {
                        startActivity(Intent(Settings.ACTION_ACCESSIBILITY_SETTINGS))
                    } catch (e: Exception) {
                        toast("Cannot open settings")
                    }
                } else {
                    toast("Open Battery, choose Unrestricted. Also remove this app from any 'sleeping apps' list.")
                    try {
                        val i = Intent(Settings.ACTION_REQUEST_IGNORE_BATTERY_OPTIMIZATIONS)
                        i.data = Uri.parse("package:" + packageName)
                        startActivity(i)
                    } catch (e: Exception) {
                        openAppInfo()
                    }
                }
            }
            .setNegativeButton("Close", null)
            .show()
    }

    @Suppress("DEPRECATION")
    private fun handleShare(i: Intent?) {
        if (i == null) return
        val a = i.action
        if (a != Intent.ACTION_SEND && a != Intent.ACTION_SEND_MULTIPLE) return
        val uris = ArrayList<Uri>()
        val texts = ArrayList<String>()
        if (a == Intent.ACTION_SEND) {
            val u = i.getParcelableExtra<Uri>(Intent.EXTRA_STREAM)
            if (u != null) {
                uris.add(u)
            } else {
                val t = i.getCharSequenceExtra(Intent.EXTRA_TEXT)
                if (t != null && t.isNotEmpty()) texts.add(t.toString())
            }
        } else {
            val l = i.getParcelableArrayListExtra<Uri>(Intent.EXTRA_STREAM)
            if (l != null) uris.addAll(l)
        }
        if (uris.isEmpty() && texts.isEmpty()) return
        i.action = null
        core.copyFiles(uris, texts)
        toast("Sending to your other devices...")
    }

    private fun copyLatest() {
        if (core.inbox.isEmpty()) {
            toast("Nothing received yet")
            return
        }
        if (core.putBatchOnClipboard(core.inbox[0])) {
            toast("Copied! Now long-press in any app and tap Paste")
        } else {
            toast("Could not copy to clipboard")
        }
    }

    private fun doPaste(batchId: String?) {
        var b: Batch? = null
        for (x in core.inbox) {
            if (batchId == null || x.id == batchId) {
                b = x
                break
            }
        }
        if (b == null) {
            toast("Nothing received yet")
            return
        }
        var needsFolder = false
        for (i in b.items) {
            if (!i.isText) needsFolder = true
        }
        val f = core.folderUri()
        if (needsFolder && f == null) {
            pendingPasteId = b.id
            toast("Choose a folder where pasted files are saved")
            pickFolder()
            return
        }
        core.pasteBatch(b, if (f != null) Uri.parse(f) else null)
    }

    // ---- keyboard shortcuts (buttons are non-focusable so keys reach here) ----

    override fun dispatchKeyEvent(event: KeyEvent): Boolean {
        if (event.action == KeyEvent.ACTION_DOWN && event.repeatCount == 0 && event.isCtrlPressed) {
            when (event.keyCode) {
                KeyEvent.KEYCODE_O -> {
                    openFiles()
                    return true
                }
                KeyEvent.KEYCODE_T -> {
                    copyTextDialog()
                    return true
                }
                KeyEvent.KEYCODE_V -> {
                    copyLatest()
                    return true
                }
                KeyEvent.KEYCODE_B -> {
                    sendClipboard()
                    return true
                }
                KeyEvent.KEYCODE_R -> {
                    core.resend()
                    return true
                }
                KeyEvent.KEYCODE_D -> {
                    core.clearAll()
                    return true
                }
            }
        }
        return super.dispatchKeyEvent(event)
    }
}


// Forms post to the Cangjie application. The live HTML response displays one
// snapshot at a time and keeps idle controls in place while the user edits.
import std.net.*
import std.convert.*

class Request {
    let method: String
    let path: String
    let host: String
    let origin: String
    let body: String
    init(line: Array<String>, host: String, origin: String, body: String) {
        method = line[0]
        path = line[1]
        this.host = host
        this.origin = origin
        this.body = body
    }
}

func readRequest(socket: TcpSocket): Request {
    let bytes = Array<Byte>(16384, repeat: 0)
    var used: Int64 = 0
    var end: ?Int64 = None
    while (end.isNone()) {
        if (used == bytes.size) { throw IllegalArgumentException("Header too large") }
        let n = socket.read(bytes[used..])
        if (n == 0) { throw IllegalArgumentException("Incomplete headers") }
        let start = max(0, used - 3)
        used += n
        for (i in start..(used - 3)) {
            if (bytes[i] == 13 && bytes[i+1] == 10 && bytes[i+2] == 13 && bytes[i+3] == 10) {
                end = Some(i + 4)
                break
            }
        }
    }
    let offset = end.getOrThrow()
    let lines = String.fromUtf8(bytes[..offset-4]).split("\r\n")
    let line = lines[0].split(" ")
    if (line.size != 3) { throw IllegalArgumentException("Invalid request line") }
    var length: ?Int64 = None
    var host = ""
    var origin = ""
    for (header in lines[1..]) {
        let pair = header.split(":", 2)
        if (pair.size != 2) { throw IllegalArgumentException("Invalid header") }
        let value = pair[1].trimAscii()
        match (pair[0].toAsciiLower()) {
            case "content-length" =>
                if (length.isSome()) { throw IllegalArgumentException("Duplicate length") }
                length = Some(Int64.parse(value))
            case "host" => host = value
            case "origin" => origin = value
            case "transfer-encoding" => throw IllegalArgumentException("Unsupported request framing")
            case _ => ()
        }
    }
    let size = length ?? 0
    if (size < 0 || size > 64) { throw IllegalArgumentException("Invalid form size") }
    let body = Array<Byte>(size, repeat: 0)
    var copied = min(used - offset, size)
    bytes[offset..offset+copied].copyTo(body)
    while (copied < size) {
        let n = socket.read(body[copied..])
        if (n == 0) { throw IllegalArgumentException("Incomplete form") }
        copied += n
    }
    Request(line, host, origin, String.fromUtf8(body))
}

func headers(status: String): String {
    "HTTP/1.1 ${status}\r\nConnection: close\r\nCache-Control: no-store\r\n" +
        "Content-Type: text/html; charset=utf-8\r\n" +
        "Content-Security-Policy: default-src 'none'; style-src 'unsafe-inline'; " +
        "frame-src 'self'; frame-ancestors 'self'; form-action 'self'\r\n"
}

func reply(socket: TcpSocket, status: String, body: String): Unit {
    socket.write((headers(status) + "Content-Length: ${body.size}\r\n\r\n" + body).toArray())
}

func streamPage(view: BrowserUI, socket: TcpSocket): Unit {
    // Connection-close framing lets the HTML parser render each write immediately.
    socket.write((headers("200 OK") + "\r\n" +
        "<!doctype html><html lang='en'><meta charset='utf-8'><title>Controls</title>" +
        "<meta name='viewport' content='width=device-width, initial-scale=1'>" +
        "<style>section:has(~section){display:none}body{font:1rem system-ui;margin:1.5rem}" +
        "main{max-width:34rem;margin:auto}form{margin-block:1rem}button{font:inherit}" +
        "input[type=range]{vertical-align:middle}</style>" +
        "<iframe hidden name='eventReceipt' title='Event response'></iframe><main>").toArray())
    var observed: Int64 = -1
    var snapshots = 0
    while (snapshots < 128) {
        let previous = observed
        let (revision, markup, finished) = synchronized(view.mutex) {
            if (view.revision == observed && !view.closed) {
                view.changed.waitUntil({ => view.closed || view.revision != previous }, timeout: 10 * Duration.second)
            }
            let html = StringBuilder()
            if (view.closed) {
                html.append("<section><p>Session closed.</p></section>")
            } else if (view.revision != observed) {
                html.append("<section>")
                for (control in view.controls) { html.append(control.html()) }
                html.append("<form method='post' action='/close'><button>Close session</button></form></section>")
            } else {
                // A heartbeat detects abandoned tabs without replacing their controls.
                html.append(" ")
            }
            (view.revision, html.toString(), view.closed)
        }
        socket.write(markup.toArray())
        if (finished) { return }
        if (previous != revision) { snapshots++ }
        observed = revision
    }
    // Bound the number of superseded controls retained by an open tab.
    socket.write("</main><meta http-equiv='refresh' content='0;url=/controls'></html>".toArray())
}

func submit(view: BrowserUI, id: Int64, body: String): Bool {
    synchronized(view.mutex) {
        let item = view.find(id)
        if (item.isNone() || view.closed) { return false }
        let control = item.getOrThrow()
        if (!control.enabled) { return false }
        match (control.kind) {
            case Label => return false
            case Button =>
                if (!body.isEmpty()) { return false }
                view.events.add((1, id, 0))
            case Slider =>
                if (!body.startsWith("value=")) { return false }
                let parsed = Int64.tryParse(body[6..])
                if (parsed.isNone()) { return false }
                let value = parsed.getOrThrow()
                if (value < control.low || value > control.high) { return false }
                control.value = value
                view.events.add((2, id, value))
        }
        view.touch()
        return true
    }
}

func handle(view: BrowserUI, socket: TcpSocket): Unit {
    socket.readTimeout = 5 * Duration.second
    socket.writeTimeout = 5 * Duration.second
    let r = try { readRequest(socket) } catch (_: Exception) {
        reply(socket, "400 Bad Request", "Invalid request")
        return
    }
    if (r.host != view.authority || (r.method == "POST" && r.origin != "http://" + view.authority)) {
        reply(socket, "403 Forbidden", "Invalid origin")
    } else if (r.method == "GET" && r.path == "/") {
        // The outer page finishes loading independently of the live HTML response.
        reply(socket, "200 OK", "<!doctype html><html lang='en'><meta charset='utf-8'>" +
            "<title>Controls</title><meta name='viewport' content='width=device-width, initial-scale=1'>" +
            "<style>body{margin:0}iframe{display:block;width:100%;height:100vh;border:0}</style>" +
            "<iframe loading='lazy' src='/controls' title='Application controls'></iframe></html>")
    } else if (r.method == "GET" && r.path == "/controls") {
        streamPage(view, socket)
    } else if (r.method == "POST" && r.path.startsWith("/event/")) {
        let id = Int64.tryParse(r.path[7..])
        if (id.isSome() && submit(view, id.getOrThrow(), r.body)) {
            reply(socket, "200 OK", "")
        } else {
            reply(socket, "400 Bad Request", "Invalid control or value")
        }
    } else if (r.method == "POST" && r.path == "/close") {
        try { reply(socket, "200 OK", "<title>Session closed</title><p>Session closed.</p>") }
        finally { view.close() }
    } else {
        reply(socket, "404 Not Found", "Not found")
    }
}

func serveView(view: BrowserUI): Unit {
    try {
        while (true) {
            let socket = view.listener.accept()
            spawn { =>
                try { handle(view, socket) } catch (_: SocketException) {
                    // Browsers cancel outstanding refresh requests during navigation.
                } finally { socket.close() }
            }
        }
    } catch (e: SocketException) {
        if (!synchronized(view.mutex) { view.closed }) { println(e) }
    } finally { view.close() }
}

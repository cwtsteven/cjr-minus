// Native integration checks. Compile this main with BrowserUI.cj and BrowserHTTP.cj.
import std.net.*
import std.convert.*

func require(ok: Bool, message: String): Unit {
    if (!ok) { throw Exception(message) }
}

func connect(view: BrowserUI): TcpSocket {
    let port = UInt16.parse(view.authority.split(":")[1])
    let socket = TcpSocket("127.0.0.1", port)
    socket.connect()
    socket.readTimeout = 5 * Duration.second
    return socket
}

// Read a complete ASCII marker even when TCP splits it between reads.
func readThrough(socket: TcpSocket, marker: String): String {
    let bytes = Array<Byte>(16384, repeat: 0)
    var size = 0
    while (size < bytes.size) {
        let n = socket.read(bytes[size..])
        if (n == 0) { break }
        size += n
        let text = String.fromUtf8(bytes[..size])
        if (text.contains(marker)) { return text }
    }
    throw Exception("Missing response marker: " + marker)
}

func post(view: BrowserUI, path: String, body: String, origin: String): String {
    let socket = connect(view)
    try {
        socket.write(("POST ${path} HTTP/1.1\r\nHost: ${view.authority}\r\nOrigin: ${origin}\r\n" +
            "Content-Type: application/x-www-form-urlencoded\r\nContent-Length: ${body.size}\r\n\r\n" + body).toArray())
        return readThrough(socket, "\r\n\r\n")
    } finally { socket.close() }
}

func checkView(view: BrowserUI): Unit {
    let origin = "http://" + view.authority
    uiLabel(view, 1, "A < B & C")
    uiButton(view, 2, "Reset")
    uiSlider(view, 3, "Level", -10, 100, 10)
    try (stream = connect(view)) {
        let get = "GET /controls HTTP/1.1\r\nHost: ${view.authority}\r\n\r\n"
        stream.write(get.toArray())
        let first = readThrough(stream, "</section>")
        require(first.contains("A &lt; B &amp; C"), "Caption must be escaped")
        require(first.contains("value='10'"), "Initial slider value")

        let waiter = spawn { => uiNextEvent(view) }
        uiSetText(view, 1, "Updated while waiting")
        require(readThrough(stream, "</section>").contains("Updated while waiting"), "Live update")
        uiSetEnabled(view, 2, false)
        require(post(view, "/event/2", "", origin).startsWith("HTTP/1.1 400"), "Disabled button")
        require(post(view, "/event/3", "value=101", origin).startsWith("HTTP/1.1 400"), "Out-of-range slider")
        require(post(view, "/event/3", "value=-7", "").startsWith("HTTP/1.1 403"), "Same-origin form")
        require(post(view, "/event/3", "value=-7", origin).startsWith("HTTP/1.1 200"), "Slider commit")
        let change = waiter.get(5 * Duration.second)
        require(change[0] == 2 && change[1] == 3 && change[2] == -7, "Slider event")

        uiSetValue(view, 3, 25)
        uiSetEnabled(view, 2, true)
        try (refreshed = connect(view)) {
            refreshed.write(get.toArray())
            require(readThrough(refreshed, "</section>").contains("value='25'"), "Refresh restores current value")
        }

        require(post(view, "/event/2", "", origin).startsWith("HTTP/1.1 200"), "Button click")
        require(post(view, "/event/3", "value=19", origin).startsWith("HTTP/1.1 200"), "Second commit")
        let click = uiNextEvent(view)
        let second = uiNextEvent(view)
        require(click[0] == 1 && click[1] == 2, "No event from programmatic changes")
        require(second[0] == 2 && second[1] == 3 && second[2] == 19, "FIFO event delivery")

        let last = spawn { => uiNextEvent(view) }
        require(post(view, "/close", "", origin).startsWith("HTTP/1.1 200"), "Browser session closure")
        require(last.get(5 * Duration.second)[0] == 0, "Closing wakes a consumer")
        require(uiNextEvent(view)[0] == 0, "Closure remains visible")
    }
}

main() {
    let view = uiOpen()
    try { checkView(view) } finally { uiClose(view) }
    println("Browser UI checks passed")
}

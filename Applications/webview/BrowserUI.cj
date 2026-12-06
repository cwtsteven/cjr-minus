// Native primitives used by the cjrminus webview bindings. One view owns one listener.
import std.collection.*
import std.sync.*
import std.net.*

type UiEvent = (Int64, Int64, Int64) // kind (closed/click/change), control ID, value

enum ControlKind { Label | Button | Slider }

func htmlText(text: String): String {
    text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
}

class Control {
    let kind: ControlKind
    let id: Int64
    var text: String
    let low: Int64
    let high: Int64
    var value: Int64
    var enabled = true

    init(kind: ControlKind, id: Int64, text: String, low!: Int64 = 0,
         high!: Int64 = 0, value!: Int64 = 0) {
        this.kind = kind
        this.id = id
        this.text = text
        this.low = low
        this.high = high
        this.value = value
    }

    func html(): String {
        let caption = htmlText(text)
        let disabled = if (enabled) { "" } else { " disabled" }
        let form = "<form method='post' action='/event/${id}' target='eventReceipt'>"
        match (kind) {
            case Label => "<p>${caption}</p>"
            case Button => form + "<button${disabled}>${caption}</button></form>"
            case Slider => form + "<label>${caption} <input type='range' name='value' " +
                "min='${low}' max='${high}' value='${value}'${disabled}></label> " +
                "<output>${value}</output> <button${disabled}>Apply</button></form>"
        }
    }
}

class BrowserUI {
    let listener = TcpServerSocket(bindAt: IPSocketAddress("127.0.0.1", 0))
    let mutex = Mutex()
    let changed = synchronized(mutex) { mutex.condition() }
    let controls = ArrayList<Control>()
    let events = ArrayList<UiEvent>()
    var closed = false
    var revision: Int64 = 0

    init() { listener.bind() }

    prop authority: String { get() { listener.localAddress.toString() } }

    // Call only with mutex held.
    func touch(): Unit {
        revision++
        changed.notifyAll()
    }

    func find(id: Int64): ?Control {
        for (control in controls) {
            if (control.id == id) { return control }
        }
        return None
    }

    func add(control: Control): Unit {
        synchronized(mutex) {
            if (find(control.id).isSome()) { throw IllegalArgumentException("Duplicate control ID") }
            controls.add(control)
            touch()
        }
    }

    func update(id: Int64, edit: (Control) -> Unit): Unit {
        synchronized(mutex) {
            edit(find(id).getOrThrow())
            touch()
        }
    }

    func nextEvent(): UiEvent {
        synchronized(mutex) {
            while (events.isEmpty() && !closed) { changed.wait() }
            if (events.isEmpty()) { return (0, 0, 0) }
            return events.remove(at: 0)
        }
    }

    func close(): Unit {
        synchronized(mutex) {
            if (closed) { return }
            closed = true
            touch()
        }
        listener.close()
    }
}

func uiOpen(): BrowserUI {
    let view = BrowserUI()
    spawn { => serveView(view) }
    println("http://${view.authority}/")
    return view
}

func uiClose(view: BrowserUI): Unit { view.close() }
func uiNextEvent(view: BrowserUI): UiEvent { view.nextEvent() }
func uiLabel(view: BrowserUI, id: Int64, text: String): Unit {
    view.add(Control(Label, id, text))
}
func uiButton(view: BrowserUI, id: Int64, text: String): Unit {
    view.add(Control(Button, id, text))
}
func uiSlider(view: BrowserUI, id: Int64, text: String, low: Int64, high: Int64, value: Int64): Unit {
    if (low > value || value > high) { throw IllegalArgumentException("Invalid slider range or value") }
    view.add(Control(Slider, id, text, low: low, high: high, value: value))
}
func uiSetText(view: BrowserUI, id: Int64, text: String): Unit {
    view.update(id) { control => control.text = text }
}
func uiSetEnabled(view: BrowserUI, id: Int64, enabled: Bool): Unit {
    view.update(id) { control => control.enabled = enabled }
}
func uiSetValue(view: BrowserUI, id: Int64, value: Int64): Unit {
    view.update(id) { control =>
        match (control.kind) {
            case Slider =>
                if (value < control.low || value > control.high) {
                    throw IllegalArgumentException("Slider value out of range")
                }
                control.value = value
            case _ => throw IllegalArgumentException("Expected a slider")
        }
    }
}

// Each readable CJR cell holds one UTF-8 byte. Copy before returning to the caller.
func uiUtf8(cells: CPointer<Int64>, count: Int64): String {
    let bytes = Array<UInt8>(count, { i =>
        let n = unsafe { (cells + i).read() }
        if (n < 0 || n > 255) { throw IllegalArgumentException("Invalid byte") }
        UInt8(n)
    })
    String.fromUtf8(bytes)
}

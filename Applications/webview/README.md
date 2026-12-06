# cjrminus browser UI

A compiled Cangjie application serves its controls directly to a local browser tab. Cangjie owns the widget state, accepts HTML form submissions, and streams updated HTML back to the browser. The runtime dependencies are Cangjie 1.0.5 and a current browser. Lean is used to generate Cangjie from cjrminus source.

## Typical application architecture

```mermaid
flowchart TB
    browser["Browser tab"]
    subgraph process["Local Cangjie process"]
        subgraph app["Application"]
            main["Main task"] -->|spawn| worker["Event worker"]
        end
        subgraph library["Webview library"]
            input["HTTP form handler"] -->|enqueue| queue["Event queue"]
            input -->|store submitted slider value| controls["Widget state"]
            controls -->|render current controls| output["HTML stream"]
        end
        main -->|openView and create controls| controls
        queue -->|nextEvent returns| worker
        worker -->|setText, setValue, setEnabled| controls
    end
    browser -->|form POST over loopback| input
    output -->|updated HTML over loopback| browser
```

For example, pressing **Reset level** queues a button click. The worker wakes, restores the slider to 50, and disables the button. The HTML stream carries those changes back to the tab. While the worker waits for the next event, other application tasks can still update the view.

## Run the controls fixture

From the repository root, in a shell configured for the Cangjie toolchain, run:

```sh
cd Applications/webview
mkdir -p ../../.lake/webview
cjc BrowserUI.cj BrowserHTTP.cj controls.cj -o ../../.lake/webview/controls
../../.lake/webview/controls
```

Open the printed loopback URL. Move **Level** and press **Apply**. The cjrminus event handler changes the status and enables **Reset level**. Reset returns the slider to 50. Refreshing the tab restores the current controls. **Close session** ends the application. Closing just the tab leaves the application available at the same URL.

## Use from cjrminus

Import `Webview` and open `Cjr.Webview`. Each helper constructs a `Cjr.Expr`. Bind `openView` to an immutable variable, then pass that view to the following operations.

- `label view id caption`, `button view id caption`, and `slider view id caption low high value` add controls in order. Give each control a distinct integer ID. Supply inclusive integer bounds and an initial value in range.
- `text "Track title"` constructs a caption. For runtime text, `fromUtf8 cells count` copies UTF-8 from a caller-owned allocation with one byte per integer cell.
- `setText view id caption`, `setEnabled view id flag`, and `setValue view id value` update the display. Use `setEnabled` for buttons and sliders and `setValue` for sliders.
- `nextEvent view` waits for one event. Read its `eventKind`, `eventId`, and `eventValue`. A `clicked` event carries the button ID. A `changed` event carries the slider ID and the submitted value. Programmatic changes produce zero input events.
- `closeView view` closes the listener and wakes waiters. Consumers drain accepted events in order, then receive `closed`. Repeated close calls are safe.

[Controls.lean](Controls.lean) shows the complete event loop. A cjrminus worker waits in `nextEvent` while the main task updates a label, then joins the worker with `get`. The native adapter releases the view mutex while waiting and sends network responses outside the lock.

The cjrminus helpers emit calls to the two native Cangjie files used in the build above. The core interpreter has no browser I/O rules. Native Cangjie callers can also call the `ui…` functions in [BrowserUI.cj](BrowserUI.cj) directly using Cangjie strings.

The browser submits sliders on **Apply**. Each visible update renders the current set of controls, so an application update during an edit can replace an unsubmitted slider position. This API supplies the controls for a player. The application supplies playback.

## Check the native interface

From this directory, run:

```sh
mkdir -p ../../.lake/webview
cjc BrowserUI.cj BrowserHTTP.cj TestBrowser.cj -o ../../.lake/webview/test-browser
../../.lake/webview/test-browser
```

The checks use real loopback connections to exercise live updates, event order, slider bounds, disabled controls, refresh, and closure while a consumer waits.

## Regenerate the fixture

From the repository root with the pinned Lean toolchain on your path, run:

```sh
lake build Cjr.Cangjie.Emit
mkdir -p .lake/webview
export LEAN_PATH="$PWD/.lake/webview:$PWD/.lake/build/lib/lean"
cd Applications/webview
lean -o ../../.lake/webview/Webview.olean Webview.lean
lean --run Controls.lean controls.cj
```

The checked-in [controls.cj](controls.cj) can be built and run independently of this generation step.

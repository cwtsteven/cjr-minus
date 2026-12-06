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

## Race-freedom proof

With the repository's pinned Lean toolchain on your path, run this from the repository root.

```sh
Applications/webview/check-race-freedom.sh
```

The check builds the proofs, replays the controls fixture, audits the theorem dependencies for unexpected axioms, and compares the emitted Cangjie with the checked-in fixture. Running the compiled application still requires only Cangjie and the browser.

**Guarantee.** The Lean theorem `Cjr.Webview.Direct.controls_raceFree` covers every finite execution prefix of the fully expanded `Controls.program.main`, for every thread schedule and every browser event sequence admitted by the host. It uses the existing concurrent cjrminus machine for ordinary instructions. The proof tracks allocations through substitutions, exception cleanup, spawn, and join. At every prefix, the repository’s race detector returns `none`. This excludes both definite races and conflicts whose ordering would require an edge from a failed future. [Controls proof](Proof/ControlsProof.lean) · [Unmonitored execution and happens-before](Proof/OwnershipTrace.lean)

**Using the library concurrently.** `Cjr.Webview.api_raceFree` is the compositional theorem for clients of the helpers. It permits shared caller data when the caller orders its conflicting accesses, including accesses during argument evaluation. The library model checks a source template against the original expression and runs each literal allocation, store, host read, and free separately on the CJR heap. All other calls and arguments run through the host-aware concurrent machine. [API theorem](Proof/RaceFreedom.lean) · [Caller contract](Proof/Separation.lean) · [Library semantics](Proof/Linked.lean)

- For `fromUtf8 cells count`, supply a nonnegative byte count and keep the range readable with valid UTF-8 throughout the copy. The host reads one integer cell per byte and retains only the copied data. Order any conflicting write or free against the read. For example, join a copying task successfully before freeing its input.
- For `text caption`, the helper creates and frees its own allocation. `text_readable` derives the buffer precondition from the caller’s obligation to respect private memory. `caption_step_enabled` proves each next byte operation can run, including when another task has just freed a different caption. An empty caption reserves one cell and reads zero bytes. Multibyte captions use the UTF-8 byte count. `Direct.text_raceFree` also checks the expanded helper for every Lean string. [Heap and copy proofs](Proof/Lifetime.lean) · [Private memory across caller steps](Proof/Framing.lean)
- The controls fixture discharges its caller obligations. The worker’s mutable `running` slot belongs to that thread. The main task and the worker can allocate, copy, and free captions concurrently. [Fixture obligations](Proof/RaceFreedom.lean)

**Host contract.** View handles are opaque to client code. The environment may withhold input, deliver clicks or slider changes, or signal closure. The model allows arbitrary event IDs and values, so the proof also covers the narrower event stream produced by the browser. Host-owned widget updates and queue operations are assumed to be synchronized. The guarantee concerns cjrminus code under this contract. Verification of the handwritten Cangjie synchronization and HTTP implementation is outside its scope. [Host semantics](Proof/Host.lean)

**Execution checks.** Lean checks a concrete execution that opens the view, leaves the worker waiting while the main task sets **Ready**, processes a slider change and a reset click, observes closure, and joins the worker. Every event in that execution passes the detector. Another schedule pauses the main task inside its copy of **Ready** while the worker copies **Level changed** and frees its buffer. Lean checks that the main task’s buffer remains live at the same address. The negative example lets the parent free a borrowed buffer before joining its reader. Lean checks that the worker’s read and the parent’s deallocation on the same cell produce a definite race. [Expanded execution and counterexample](Proof/HostRuns.lean) · [Library-model execution](Proof/LinkedRuns.lean)

## Event delivery, progress and visible state

The [concurrency proof report](CONCURRENCY.md) gives the Lean statements, host assumptions and check command for FIFO event delivery, responsiveness, shutdown, snapshot consistency and status ordering. It includes a checked schedule in which the controls worker writes **Level changed** before the main task overwrites it with **Ready**.

# Concurrency properties of the cjrminus webview

Lean proves FIFO delivery, progress for a scheduled widget update, orderly shutdown under fairness, and coherent snapshots under the webview host contract. It also proves two limits of the current API. A browser can observe the intermediate state between two setters. In the actual controls program, the startup task can overwrite the event worker’s status with `Ready`.

## 1. Every accepted event goes to one consumer, in FIFO order

For every sequence of queue actions `a` and every finite prefix of length `n`, `Delivery.reliable` proves the following invariant.

```lean
let q := run a n
q.delivered.map Prod.snd ++ q.pending = q.accepted ∧
((q.delivered.map Prod.snd ++ q.pending).map Entry.ticket).Nodup
```

Each accepted occurrence has its own ticket, so two identical clicks remain distinct. Each delivery records the receiving thread. The invariant says that all consumers together receive a prefix of the accepted sequence, with the same payloads in the same order. The rest stay queued. `log_receipt` relates the delivery history to the individual poll that returned each event.

The liveness theorem `Delivery.eventually_delivered` adds one assumption. From every point in the run there is a later poll by some consumer. Then, for every event already accepted at index `k`, there is a later prefix whose delivery history has that same event at index `k`. Producers may continue submitting indefinitely. The guarantee begins when the host accepts a valid submission. Retrying an HTTP request can create a second accepted occurrence. [Queue proofs](Proof/EventDelivery.lean) · [Projection from view actions to queue actions](Proof/ViewProtocol.lean)

## 2. A waiting worker or stalled socket permits other GUI work

```lean
theorem edit_progress (ok : applyMutation s.view.widgets m = some ws) :
    (step s (.edit m)).view = {s.view with widgets := ws, revision := s.view.revision+1} ∧
    (step s (.edit m)).inFlight = s.inFlight
```

`Protocol.idle_poll` proves that polling an empty open view selects the blocking ABI input and leaves the view unchanged. `Protocol.edit_progress` says that for **every** state and every valid mutation, one scheduled edit commits all its widget changes, increments the revision once and preserves every in-flight socket frame. No socket needs to finish and no input needs to arrive first. `send_outside_view` proves that completing a send leaves the view unchanged. These are progress guarantees in application turns. A claim in milliseconds would also require bounds on scheduling, lock acquisition, rendering and network service. [View steps](Proof/ViewProtocol.lean) · [Blocking and successful ABI transitions](Proof/ProtocolABI.lean)

`ControlsConcurrency.edit_while_waiting` checks this case on the expanded `Controls.program.main`. The event worker reaches a point where `nextEvent` blocks on idle input. The main task writes `Ready` while the worker stays at that call. Both ends of this prefix are reachable by the real cjrminus transition rules with the webview host. [Fixture proof](Proof/ControlsConcurrency.lean)

## 3. Close drains the queue and allows the worker to join

```lean
theorem eventually_drained (fair : PollsRecur a) (hc : (run a i).closed = true) :
    ∃ j ≥ i, ∀ s ≥ j, (run a s).closed = true ∧ (run a s).pending = []
```

`Protocol.close_twice` proves equality of the entire host-protocol state after one close and after two. `Delivery.closed_forever` proves that once closed, a view stays closed and its list of accepted events stops growing. With recurring polls, `eventually_drained` proves that the queue becomes permanently empty. Every particular consumer that continues polling eventually receives `closed`, by `waiter_observes_closure`. A waiter can first receive the last accepted event after close, as `last_event_then_closed` demonstrates. [Queue proofs](Proof/EventDelivery.lean) · [View closure](Proof/ViewProtocol.lean)

`Shutdown.fair_shutdown` covers a single-consumer loop and a joining parent. Start with any finite backlog in a closed view, even partway through a handler. Give each event any finite handling cost. If the worker and parent each continue to receive turns, some later state has an empty queue, a returned worker and a successful join. The proof counts remaining handler steps, dequeues and the final poll. Late submissions and idle turns cannot increase this count. [Event-loop theorem](Proof/WorkerShutdown.lean)

`ControlsConcurrency.fixture_fair_join` gives a separate result for the **actual fixture**. Start at the reachable checkpoint where the main task has written `Ready` and is waiting on the worker, and the worker is waiting for input. From this cut, let the drained host offer closure. Every fair schedule of main, worker and idle turns eventually records observation of the worker’s future and a unit return from main. Lean checks each enabled successor in a finite progress certificate. The concrete theorem starts at this cut. The arbitrary-backlog theorem above uses the event-loop model. [Concrete fair-join proof](Proof/ControlsConcurrency.lean) · [Fixture execution including slider, reset and close](Proof/HostRuns.lean)

## 4. Every snapshot comes from one committed revision

```lean
theorem snapshot_origin (a : Nat → Action) {n socket frame}
    (sent : output (run a n) (.send socket) = some frame) :
    ∃ k < n, a k = .capture socket ∧ image (run a k).view = frame
```

For every action trace, socket and frame available to send, `Protocol.snapshot_origin` proves that the entire frame equals the image of the view at one earlier capture on that socket. The revision, closed flag and widget contents all come from that capture. `socket_revision_order` proves that successive frames sent on the same socket have nondecreasing revisions. A slow connection can skip revisions. Different connections can be showing different revisions. [Snapshot proofs](Proof/ViewProtocol.lean)

`Protocol.slider_commit` proves that accepting a slider submission updates the widgets and enqueues the corresponding change event in one step. Separate API calls each have their own commit. In `setters_can_be_seen_separately`, the application sets a slider to 50, a socket captures it, and the application disables it. The socket still holds the coherent image `(50, enabled)` while the current view is `(50, disabled)`. An application that requires both changes to appear together would need a grouped-update operation. [Atomic submission and two-setter counterexample](Proof/ViewProtocol.lean)

## 5. A startup message can overwrite an event result

```lean
def NoStaleReady (start : RunState) : Prop :=
  ∀ a b, Prefix start a → Prefix a b →
    (latestStatus a).map Prod.fst = some ⟨1⟩ →
    latestStatus b ≠ some (⟨0⟩,bytes "Ready")

theorem fixture_allows_stale_ready : ¬NoStaleReady fixtureStart
```

`ControlsConcurrency.NoStaleReady` states a property of the actual cjrminus call history. For every two successive reachable prefixes, if the most recent status write at the first cut came from the worker, the latest status at the second cut cannot be the main task’s `Ready`. Lean proves **the negation** for `Controls.program.main`. The kernel checks this schedule.

1. Main creates the controls and spawns the worker before writing `Ready`.
2. The worker receives slider event `(id = 3, value = 51)`, writes `Level changed`, and waits for another event.
3. Main resumes and writes `Ready` to that same label.

The witness checks the **most recent** write at both cuts, including the view handle, widget ID, writer and caption bytes. A browser capture between the two updates can therefore reflect a different status from a later capture. Both writes are synchronized. Their application-level order is the issue. [Predicate and counterexample](Proof/ControlsConcurrency.lean) · [Program source](Controls.lean)

The positive guarantee `Protocol.status_until_next_write` holds for all protocol traces. Once a widget has a given caption, it retains that caption over any interval in which no text setter targets that widget. Browser forms, other widget edits, polls, captures and sends may interleave throughout. Publishing `Ready` before spawning the event worker would remove the conflicting startup write in this fixture. [Caption preservation proof](Proof/StatusOrder.lean)

## Host assumptions and proof boundary

The queue and rendering proofs model one allocated view, any number of consumer identities and any number of sockets. A host step represents a critical section for a widget change, accepted form, dequeue, close or snapshot capture. A send uses a previously captured immutable frame. Revisions use natural numbers, which assumes the native counter stays in range. A frame represents the control contents or closed screen. HTTP parsing, heartbeat bytes, browser painting and socket failures are outside the model. The Cangjie adapter uses a view mutex and sends captured markup after leaving the critical section. Verifying that implementation against the contract is separate work. [Native widget and queue code](BrowserUI.cj) · [Native submissions and rendering](BrowserHTTP.cj)

`Protocol.queue_projection` connects the view and delivery histories. `poll_abi`, `edit_abi`, `close_abi` and `invoke_abi` relate protocol operations to the existing host-aware cjrminus machine, including a blocked poll and the exact returned payload. `step_represents` preserves agreement with that machine’s record of closed handles. The API bridge concerns calls on allocated handles with valid widget arguments. Ordinary cjrminus instructions in the fixture proofs use the repository’s concurrent semantics. [ABI proofs](Proof/ProtocolABI.lean) · [Host semantics](Proof/Host.lean)

## Reproduce the check

From the repository root with the pinned Lean toolchain on the path, run

```sh
Applications/webview/check-race-freedom.sh
```

The command compiles the property proofs and counterexamples, checks the earlier race-freedom theorems, and compares the generated Cangjie to the checked-in fixture. It also audits all theorems in the proof modules, including private replay certificates. The audit allows Lean’s standard `propext`, `Quot.sound` and `Classical.choice` and rejects additional axioms or `sorryAx`. [Check script](check-race-freedom.sh) · [Axiom audit](Proof/CheckProof.lean)

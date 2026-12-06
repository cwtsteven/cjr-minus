import ControlsProof
import LinkedRuns
import ControlsConcurrency
import StatusOrder
import WorkerShutdown
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let names := #[``Cjr.Webview.Direct.controls_raceFree, ``Cjr.Webview.Direct.text_raceFree,
    ``Cjr.Webview.Direct.direct_raceFree, ``Cjr.Webview.Direct.cleanup_disjoint_from_read, ``Cjr.Webview.text_readable, ``Cjr.Webview.api_raceFree, ``Cjr.Webview.controls_raceFree,
    ``Cjr.Webview.simultaneous_captions_disjoint, ``Cjr.Webview.caption_step_enabled, ``Cjr.Webview.controls_caption_readable, ``Cjr.Webview.fromUtf8_borrow,
    ``Cjr.Webview.Linked.fixture_prefix, ``Cjr.Webview.Linked.fixture_finishes,
    ``Cjr.Webview.Host.fixture_execution, ``Cjr.Webview.Host.fixture_observations,
    ``Cjr.Webview.Host.overlapping_execution, ``Cjr.Webview.Host.overlapping_copy_observations,
    ``Cjr.Webview.Host.fixture_history_accepted, ``Cjr.Webview.Host.badClient_prefix, ``Cjr.Webview.Host.unordered_borrow_free,
    ``Cjr.Webview.Host.borrow_conflict_observed,
    ``Cjr.Webview.Delivery.reliable, ``Cjr.Webview.Delivery.eventually_delivered,
    ``Cjr.Webview.Delivery.waiter_observes_closure, ``Cjr.Webview.Delivery.eventually_drained,
    ``Cjr.Webview.Shutdown.fair_shutdown, ``Cjr.Webview.Protocol.queue_projection, ``Cjr.Webview.Protocol.close_twice,
    ``Cjr.Webview.Protocol.edit_progress, ``Cjr.Webview.Protocol.snapshot_origin,
    ``Cjr.Webview.Protocol.status_until_next_write, ``Cjr.Webview.Protocol.socket_revision_order, ``Cjr.Webview.Protocol.slider_commit,
    ``Cjr.Webview.Protocol.setters_can_be_seen_separately, ``Cjr.Webview.Protocol.invoke_abi,
    ``Cjr.Webview.Protocol.step_represents, ``Cjr.Webview.Protocol.poll_abi,
    ``Cjr.Webview.ControlsConcurrency.edit_while_waiting,
    ``Cjr.Webview.ControlsConcurrency.fixture_fair_join,
    ``Cjr.Webview.ControlsConcurrency.fixture_allows_stale_ready]
  for n in names do
    let axioms ← collectAxioms n
    let extra := axioms.filter (fun a => !#[``propext, ``Quot.sound, ``Classical.choice].contains a)
    unless extra.isEmpty do throwError "{n} uses unexpected assumptions {extra}"
    logInfo m!"Checked {n}"

-- Include private lemmas and the reflection-generated replay certificates.
open Lean in
run_cmd do
  let env ← getEnv
  let modules := #[`Caption, `Framing, `Host, `HostClean, `HostPrefix, `HostRuns,
    `Lifetime, `Linked, `LinkedRuns, `Ownership, `OwnershipSteps, `OwnershipTrace,
    `EventDelivery, `WorkerShutdown, `ViewProtocol, `StatusOrder, `ProtocolABI, `ControlsConcurrency,
    `ControlsProof, `RaceFreedom, `Replay, `Separation, `Shell, `ShellMachine]
  let mut roots := #[]
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[index.toNat]! then
        match info with
        | .axiomInfo _ => throwError "Unexpected axiom {name}"
        | .thmInfo _ => roots := roots.push name
        | _ => pure ()
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let extra := result.axioms.filter (fun a => !#[``propext, ``Quot.sound, ``Classical.choice].contains a)
  unless extra.isEmpty do throwError "Unexpected proof dependencies {extra}"
  logInfo m!"Audited {roots.size} webview theorems"

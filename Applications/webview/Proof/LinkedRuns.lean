import Lifetime
import HostRuns

namespace Cjr.Webview.Linked
open Concurrent

/-- Execute one chosen thread with a certificate in the same step relation used
by the universal theorem. Inputs are supplied only to that thread. -/
def choose (source : Source e) (m : Machine) (tid : ThreadId) (i : Host.Input) :
    Option {n // Step source m n} := do
  let useCore : Option {n // Step source m n} := do
    match idle : m.memory.active tid with
    | none =>
      match h : ordinary m tid i with
      | some n => return ⟨n,.core idle h⟩
      | none => none
    | some _ => none
  match active : mainResult m.core.world with
  | none =>
    match look : m.core.world.threads.lookup tid with
    | none => none
    | some t =>
      match cur : m.memory.active tid with
      | some c =>
        match pending : c.pending with
        | [] => none
        | op :: rest =>
          match h : byteStep m tid t c op rest with
          | none => none
          | some n => return ⟨n,.byte look cur pending active h⟩
      | none =>
        match status : t.status, control : t.control with
        | .running, .eval (.var name) =>
          match found : source.literals.lookup name with
          | none => useCore
          | some caption =>
            match h : beginLiteral m tid caption with
            | none => none
            | some n => return ⟨n,.enter look status control found cur active h⟩
        | _, _ => useCore
  | some _ => none

abbrev Checked := {m // Prefix fixtureSource m}

def drive (tid : ThreadId) (i : Host.Input) (stop : Machine → Bool) : Nat → Checked → Checked
  | 0,m => m
  | fuel+1,m =>
    if stop m.val then m else
    match choose fixtureSource m.val tid i with
    | none => m
    | some n => drive tid i stop fuel ⟨n.val,.step m.property n.property⟩

private def start : Checked := ⟨_,.init⟩
private def fork := drive ⟨0⟩ .idle (fun m => m.core.world.nextThread == 2) 500 start
private def noStop (_ : Machine) := false
private def wait := drive ⟨1⟩ .idle noStop 150 fork
private def mainReady := drive ⟨0⟩ .idle noStop 150 wait
private def deliver (m : Checked) (i : Host.Input) :=
  drive ⟨1⟩ .idle noStop 400 (drive ⟨1⟩ i noStop 1 m)
private def changed := deliver mainReady (.change 3 51)
private def reset := deliver changed (.click 2)
private def closed := deliver reset .close
def done := drive ⟨0⟩ .idle noStop 120 closed

theorem fixture_prefix : Prefix fixtureSource done.val := done.property

private def blocked (m : Machine) : Bool :=
  (choose fixtureSource m ⟨1⟩ .idle).isNone && (choose fixtureSource m ⟨1⟩ .close).isSome

private def terminal (m : Machine) := match mainResult m.core.world with
  | some (.returned (.lit .unit)) => true
  | _ => false

def completed : Bool :=
  blocked wait.val && blocked mainReady.val &&
  terminal done.val && done.val.core.world.state.raw.isEmpty &&
  done.val.memory.history.any (fun e => match e.action with | .observe ⟨1⟩ => true | _ => false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixture_finishes : completed = true := by decide +kernel

end Cjr.Webview.Linked

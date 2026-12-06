import HostRuns
import ProtocolABI

namespace Cjr.Webview.ControlsConcurrency
open Concurrent Host
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def keepGoing (_ : RunState) := false
private def earlySlider := replay% waiting.state keepGoing ⟨1⟩ (Input.change 3 51) 1
def earlyStatus := replay% earlySlider.state keepGoing ⟨1⟩ Input.idle 600
def lateReady := replay% earlyStatus.state keepGoing ⟨0⟩ Input.idle 200

def latestStatus (s : RunState) : Option (ThreadId × List Int) :=
  s.calls.findSome? fun (tid,op,args,_) => match op,args with
    | .setText,[.lit (.float 0),.lit (.int 1),.struct vs] => do
        let bs ← vs.mapM fun v => match v with | .lit (.int n) => some n | _ => none
        return (tid,bs)
    | _,_ => none

def bytes (text : String) := text.toUTF8.data.toList.map fun b => (b.toNat : Int)

/-- A write of the startup caption cannot supersede a worker's status. -/
def NoStaleReady (start : RunState) : Prop :=
  ∀ a b, Prefix start a → Prefix a b →
    (latestStatus a).map Prod.fst = some ⟨1⟩ →
    latestStatus b ≠ some (⟨0⟩,bytes "Ready")

theorem stale_write_witness :
    Prefix fixtureStart earlyStatus.state ∧ Prefix earlyStatus.state lateReady.state ∧
    latestStatus earlyStatus.state = some (⟨1⟩,bytes "Level changed") ∧
    latestStatus lateReady.state = some (⟨0⟩,bytes "Ready") := by
  exact ⟨forked.reachable.trans (waiting.reachable.trans (earlySlider.reachable.trans earlyStatus.reachable)),
    lateReady.reachable,by decide +kernel,by decide +kernel⟩

theorem fixture_allows_stale_ready : ¬NoStaleReady fixtureStart := by
  obtain ⟨ha,hb,first,last⟩ := stale_write_witness
  exact fun h => h _ _ ha hb (by simp [first]) last

theorem edit_while_waiting :
    Prefix fixtureStart waiting.state ∧ Prefix waiting.state ready.state ∧
    blockedOnInput waiting.state ⟨1⟩ ∧ blockedOnInput ready.state ⟨1⟩ ∧
    wasSet waiting.state ⟨0⟩ "Ready" = false ∧ wasSet ready.state ⟨0⟩ "Ready" := by
  exact ⟨forked.reachable.trans waiting.reachable,ready.reachable,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- During the drained suffix, the host always offers closure. The scheduler
may run either task or neither. Failed attempts are stuttering steps. -/
inductive Turn where
  | main | worker | idle
  deriving DecidableEq

def tick (s : RunState) : Turn → RunState
  | .main => (advanceWith s ⟨0⟩ .close).getD s
  | .worker => (advanceWith s ⟨1⟩ .close).getD s
  | .idle => s

def joinedWorker (s : RunState) : Bool :=
  (match mainResult s.machine.world with | some (.returned (.lit .unit)) => true | _ => false) &&
  s.history.any (fun e => match e.action with | .observe ⟨1⟩ => true | _ => false)

/-- Certificate of finite progress from a concrete machine state. Each node
checks every enabled successor. At least one successor must be enabled. -/
def converges : Nat → RunState → Bool
  | 0,s => joinedWorker s
  | n+1,s => joinedWorker s ||
    match advanceWith s ⟨0⟩ .close, advanceWith s ⟨1⟩ .close with
    | none,none => false
    | some m,none => converges n m
    | none,some w => converges n w
    | some m,some w => converges n m && converges n w

def Fair (sched : Nat → Turn) := ∀ i t, t ≠ .idle → ∃ j ≥ i, sched j = t

/-- An enabled turn eventually runs, unless another enabled turn has
already progressed. A blocked turn, or an idle turn, preserves the state. -/
private theorem leave {x : Nat → RunState} {sched : Nat → Turn}
    (law : ∀ i, x (i+1) = tick (x i) (sched i)) (goal : RunState → Prop)
    (now : ∀ t, tick s t = s ∨ goal (tick s t))
    (enabled : goal (tick s t)) (atTurn : sched (i+d) = t) (starts : x i = s) :
    ∃ j ≥ i, goal (x j) := by
  induction d generalizing i with
  | zero =>
    change sched i = t at atTurn
    exact ⟨i+1,by omega,by rwa [law,starts,atTurn]⟩
  | succ d ih =>
    rw [Nat.add_succ,← Nat.succ_add] at atTurn
    cases now (sched i) with
    | inl he =>
      obtain ⟨j,hj,done⟩ := ih atTurn (by rw [law,starts,he])
      exact ⟨j,by omega,done⟩
    | inr he => exact ⟨i+1,by omega,by rwa [law,starts]⟩

theorem fair_join {x : Nat → RunState} {sched : Nat → Turn}
    (fair : Fair sched) (law : ∀ i, x (i+1) = tick (x i) (sched i))
    (cert : converges n (x i) = true) : ∃ j ≥ i, joinedWorker (x j) = true := by
  induction n generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,cert⟩
  | succ n ih =>
    by_cases done : joinedWorker (x i) = true
    · exact ⟨i,Nat.le_refl _,done⟩
    simp only [converges,Bool.or_eq_true,done] at cert
    let goal := fun s => converges n s = true
    have go (t : Turn) (nonidle : t ≠ .idle) (enabled : goal (tick (x i) t))
        (turns : ∀ u, tick (x i) u = x i ∨ goal (tick (x i) u)) :
        ∃ j ≥ i, joinedWorker (x j) = true := by
      obtain ⟨j,le,ht⟩ := fair i t nonidle
      obtain ⟨k,hk,ok⟩ := leave law goal turns enabled (i := i) (d := j-i)
        (by simpa [Nat.add_sub_of_le le] using ht) rfl
      obtain ⟨l,hl,h⟩ := ih ok
      exact ⟨l,Nat.le_trans hk hl,h⟩
    cases hm : advanceWith (x i) ⟨0⟩ .close <;> cases hw : advanceWith (x i) ⟨1⟩ .close <;>
      simp [hm,hw] at cert
    · apply go .worker (by decide) (by simpa [goal,tick,hw] using cert)
      intro t; cases t <;> simp [goal,tick,hm,hw,cert]
    · apply go .main (by decide) (by simpa [goal,tick,hm] using cert)
      intro t; cases t <;> simp [goal,tick,hm,hw,cert]
    · apply go .main (by decide) (by simpa [goal,tick,hm] using cert.1)
      intro t; cases t <;> simp [goal,tick,hm,hw,cert]

theorem ready_converges : converges 80 ready.state = true := by decide +kernel

theorem fixture_fair_join {x : Nat → RunState} {sched : Nat → Turn}
    (start : x 0 = ready.state) (fair : Fair sched)
    (law : ∀ i, x (i+1) = tick (x i) (sched i)) :
    ∃ j, joinedWorker (x j) = true := by
  obtain ⟨j,_,done⟩ := fair_join fair law (i := 0) (n := 80) (by rw [start]; exact ready_converges)
  exact ⟨j,done⟩

end Cjr.Webview.ControlsConcurrency

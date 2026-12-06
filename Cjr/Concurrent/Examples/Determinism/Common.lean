import Cjr.Concurrent.Verification.CheckOutcomes
import Cjr.Concurrent.Examples.Witnesses

namespace Cjr.Concurrent.Examples
open Verification

def ticketTuple (x y count : Int) : Val :=
  .struct [.lit (.int x), .lit (.int y), .lit (.int count)]

def balances (a b f g : Int) : Val := .struct [.lit (.int (a-f+g)), .lit (.int (b+f-g))]

def ticketOutcomes (split : Bool) (i d : Int) (o : Outcome) : Prop :=
  o = .returned (ticketTuple i (i+d) (i+d+d)) ∨
  o = .returned (ticketTuple (i+d) i (i+d+d)) ∨
  (split = true ∧ o = .returned (ticketTuple i i (i+d)))

def transferOutcomes (sourceFirst : Bool) (a b f g : Int) (o : Outcome) : Prop :=
  o = .returned (balances a b f g) ∨ (sourceFirst = true ∧ o = .deadlock)

/-- Witnesses always pick an enabled thread, including outside the execution
used in a particular counterexample. -/
def legalize (sc : Scheduler) : Scheduler := fun prev choices =>
  match choices with
  | [] => ⟨0⟩
  | first :: rest =>
    let k := sc prev (first :: rest)
    if (first :: rest).any (fun t => decide (t = k)) then k else first

theorem legalize_legal (sc : Scheduler) : Legal (legalize sc) := by
  intro prev first rest
  simp only [legalize]
  split
  · rename_i hit
    obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp hit
    exact of_decide_eq_true eq ▸ ht
  · exact List.mem_cons_self

/-- Any list of per-step thread choices can be replayed, provided each choice is enabled. -/
theorem realizes_thread_choices (wanted : Nat → ThreadId) :
    ∃ series, LegalSeries series ∧ ∀ i prev first rest, wanted i ∈ first :: rest →
      series i prev (first :: rest) = wanted i := by
  refine ⟨fun i => legalize (fun _ _ => wanted i),fun _ => legalize_legal _,?_⟩
  intro i prev first rest mem
  have hit : (first :: rest).any (fun t => decide (t = wanted i)) = true :=
    List.any_eq_true.mpr ⟨wanted i,mem,decide_eq_true rfl⟩
  simp only [legalize,hit,↓reduceIte]

def workerFirst (worker : Nat) : Scheduler := fun _ cs =>
  (cs.find? (·.id == worker)).getD (smallest cs)

def parentThenAlternate : Scheduler := fun prev cs =>
  if cs.contains ⟨0⟩ then ⟨0⟩ else roundRobin prev cs

theorem witness (e : Expr) (o : Outcome) (sc : Scheduler) (fuel : Nat)
    (run : observe (runWith (legalize sc) fuel e Exceptions.Examples.initial) = some o) : Happens e o :=
  ⟨fun _ => legalize sc,fuel,fun _ => legalize_legal sc,by simpa using run⟩

/-- Check a concrete scheduling witness by definitional equality in the kernel,
also when integer payloads in the run are universally quantified. -/
elab "replay_schedule" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let_expr Eq _ _ rhs := ← goal.getType | throwError "expected an execution equality"
  goal.assign (← Lean.Meta.mkEqRefl rhs)
  Lean.Elab.Tactic.replaceMainGoal []

end Cjr.Concurrent.Examples

import Cjr.Concurrent.Examples.Determinism.Common
import Cjr.Concurrent.Examples.Emission

namespace Cjr.Concurrent.Examples
open Verification

/-- The two serial worker orders are realizable under either locking policy. -/
theorem tickets_serial_orders (split : Bool) (i d : Int) :
    Happens (Tickets.dispense split i d) (.returned (ticketTuple i (i+d) (i+d+d))) ∧
    Happens (Tickets.dispense split i d) (.returned (ticketTuple (i+d) i (i+d+d))) := by
  cases split <;> constructor
  case false.left => apply witness _ _ mainFirst 300; replay_schedule
  case true.left => apply witness _ _ mainFirst 300; replay_schedule
  case false.right => apply witness _ _ (workerFirst 2) 300; replay_schedule
  case true.right => apply witness _ _ (workerFirst 2) 300; replay_schedule

theorem tickets_duplicate (i d : Int) :
    Happens (Tickets.dispense true i d) (.returned (ticketTuple i i (i+d))) := by
  apply witness _ _ roundRobin 300
  replay_schedule

theorem tickets_nondeterministic (split : Bool) (i d : Int) (nonzero : d ≠ 0) :
    ¬ Deterministic (Tickets.dispense split i d) := by
  obtain ⟨a,b⟩ := tickets_serial_orders split i d
  apply nondeterministic_of_two a b
  simp [ticketTuple]
  omega

theorem transfer_serial_result (policy : Bool) (a b f g : Int) :
    Happens (Transfer.accounts policy a b f g) (.returned (balances a b f g)) := by
  cases policy <;> apply witness _ _ mainFirst 300 <;> replay_schedule

theorem transfer_deadlock (a b f g : Int) :
    Happens (Transfer.accounts true a b f g) .deadlock := by
  apply witness _ _ parentThenAlternate 300
  replay_schedule

theorem Transfer.sourceFirst_nondeterministic (a b f g : Int) :
    ¬ Deterministic (Transfer.accounts true a b f g) :=
  nondeterministic_of_two (transfer_serial_result true a b f g) (transfer_deadlock a b f g) (by simp)

/-- Observe the ordered pair of threads in a definite race report. -/
def raceThreads : RunResult → Option (Nat × Nat)
  | .diagnostic (.raceError e) _ => some (e.prior.thread.id,e.attempted.thread.id)
  | _ => none

theorem earlyRead_report_order (l r a b c d : Int) :
    let run := fun sc => runWith (legalize sc) 200 (ParallelSum.sum true l r a b c d) Exceptions.Examples.initial
    raceThreads (run mainFirst) = some (0,2) ∧ raceThreads (run roundRobin) = some (2,0) := by
  constructor
  · run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr (some (0,2) : Option (Nat × Nat))))
  · run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr (some (2,0) : Option (Nat × Nat))))

theorem lastWriter_nondeterministic : ¬ Deterministic Emission.lastWriter.body := by
  apply nondeterministic_of_two (x := .returned (.lit (.int 1))) (y := .returned (.lit (.int 2)))
  · apply witness _ _ mainFirst 200
    replay_schedule
  · apply witness _ _ roundRobin 200
    replay_schedule
  · intro eq; cases eq

end Cjr.Concurrent.Examples

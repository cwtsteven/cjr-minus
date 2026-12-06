import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

private def definiteRace : RunResult → Bool
  | .diagnostic (.raceError _) _ => true
  | _ => false

private theorem definite_witness {r : RunResult} (hit : definiteRace r = true) :
    ∃ err w, r = .diagnostic (.raceError err) w := by
  cases r <;> simp [definiteRace] at hit
  case diagnostic why w =>
    cases why <;> simp_all

/-- A single fixed scheduling strategy exposes the race for *every* payload. -/
theorem earlyRead_mainFirst_race (l r a b c d : Int) :
    ∃ err w, runWith mainFirst 200 (ParallelSum.sum true l r a b c d) Exceptions.Examples.initial =
      .diagnostic (.raceError err) w := by
  apply definite_witness
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))

theorem freeRead_mainFirst_race :
    ∃ err w, runWith mainFirst 200 Memory.freeRead Exceptions.Examples.initial =
      .diagnostic (.raceError err) w :=
  definite_witness (by decide +kernel)

theorem racingWrites_mainFirst_race :
    ∃ err w, runWith mainFirst 200 racingWrites Exceptions.Examples.initial =
      .diagnostic (.raceError err) w :=
  definite_witness (by decide +kernel)

theorem RaceFree.no_run_unresolved (safe : RaceFree e s) (schedule : Scheduler)
    (fuel : Nat) (err : Race.Error) (last : World) :
    runWith schedule fuel e s ≠ .diagnostic (.unresolvedOrdering err) last := by
  intro bad
  unfold runWith at bad
  split at bad
  · contradiction
  split at bad
  · obtain ⟨_, _, steps, hit⟩ := runTrace_stops_before_error bad
    exact (safe steps).2 hit
  · contradiction

/-- The failed get alone does not certify the read under both ordering policies. -/
theorem failedGetRead_not_raceFree : ¬ RaceFree Memory.failedGetRead := by
  obtain ⟨err,w,hit⟩ := failedGetRead_unresolved
  intro safe
  exact safe.no_run_unresolved mainFirst 200 err w hit


/-- Two workers can receive ticket zero in one data-race-free execution. -/
theorem splitLock_duplicate_tickets :
    ∃ w, Witnesses.duplicateTickets = .ok (.done (.struct [.lit (.int 0), .lit (.int 0), .lit (.int 1)]) w) := by
  let w := match Witnesses.duplicateTickets with
    | .ok (.done _ w) => w
    | _ => start Tickets.splitLock Exceptions.Examples.initial
  refine ⟨w, ?_⟩
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Witnesses.duplicateTickets))

/-- Source-first transfer admits an execution in which both workers block. -/
theorem sourceFirst_can_deadlock :
    ∃ w, Witnesses.oppositeLocks = .ok (.deadlock w) := by
  let w := match Witnesses.oppositeLocks with
    | .ok (.deadlock w) => w
    | _ => start Transfer.sourceFirst Exceptions.Examples.initial
  refine ⟨w, ?_⟩
  run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Witnesses.oppositeLocks))

end Cjr.Concurrent.Examples

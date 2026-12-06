import Cjr.Concurrent.Examples.Witnesses
import Cjr.Concurrent.Examples.Memory
import Cjr.Concurrent.Examples.Threads
import Cjr.Concurrent.Verification.Explore

namespace Cjr.Concurrent.Examples

/-- Every finite prefix from a fresh invocation, including prefixes of blocked
or infinite runs. The next choice is unrestricted; the definition does not
condition on termination, a returned value, or a fixed scheduler. -/
def RaceFree (e : Expr) (s : State := Exceptions.Examples.initial) : Prop :=
  ∀ ⦃w h tid err⦄, PrefixSteps (start e s) [] w h →
    checkedStep h tid w ≠ some (.error (.raceError err)) ∧
    checkedStep h tid w ≠ some (.error (.unresolvedOrdering err))

theorem raceFree_of_safe (h : Verification.SafeFrom (start e s) []) : RaceFree e s :=
  by intro w tr tid err pre; exact ⟨h pre, h pre⟩

theorem RaceFree.no_run_race (safe : RaceFree e s) (schedule : Scheduler)
    (fuel : Nat) (err : Race.Error) (last : World) :
    runWith schedule fuel e s ≠ .diagnostic (.raceError err) last := by
  intro bad
  unfold runWith at bad
  split at bad
  · contradiction
  split at bad
  · obtain ⟨_, _, steps, hit⟩ := runTrace_stops_before_error bad
    exact (safe steps).1 hit
  · contradiction

private def isRace : RunResult → Bool
  | .diagnostic (.raceError _) _ => true
  | _ => false

private theorem unsafe_of_run (h : isRace (runWith sched fuel e s) = true) : ¬ RaceFree e s := by
  intro safe
  cases eqn : runWith sched fuel e s <;> simp [eqn, isRace] at h
  case diagnostic reason last =>
    cases reason <;> simp_all [RaceFree.no_run_race safe]

-- The parent can attempt its read before the right worker has run. Its later
-- write then conflicts with the earlier read regardless of failed-get policy.
set_option smartUnfolding false in
set_option maxRecDepth 10000 in
theorem earlyRead_not_raceFree_forall (l r a b c d : Int) :
    ¬ RaceFree (ParallelSum.sum true l r a b c d) :=
  unsafe_of_run (sched := mainFirst) (fuel := 200) (by
    run_tac (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true)))

theorem earlyRead_not_raceFree : ¬ RaceFree ParallelSum.earlyRead :=
  earlyRead_not_raceFree_forall 0 0 1 2 3 4

theorem freeRead_not_raceFree : ¬ RaceFree Memory.freeRead :=
  unsafe_of_run (sched := mainFirst) (fuel := 200) (by decide +kernel)

theorem racingWrites_not_raceFree : ¬ RaceFree racingWrites :=
  unsafe_of_run (sched := mainFirst) (fuel := 200) (by decide +kernel)

theorem failedGetRead_unresolved :
    ∃ err w, runWith mainFirst 200 Memory.failedGetRead Exceptions.Examples.initial =
      .diagnostic (.unresolvedOrdering err) w := by
  let r := runWith mainFirst 200 Memory.failedGetRead Exceptions.Examples.initial
  have yes : (match r with | .diagnostic (.unresolvedOrdering _) _ => true | _ => false) = true := by
    decide +kernel
  cases eq : r <;> simp [eq] at yes
  case diagnostic why w =>
    cases why <;> simp_all
    exact ⟨_, _, eq⟩

set_option smartUnfolding false in
/-- The numeric payload of the simplest fork/join can be arbitrary. -/
theorem spawn_get_int_raceFree (n : Int) : RaceFree (.get (.spawn (.val (.lit (.int n))))) :=
  raceFree_of_safe (Verification.exhaustive_sound (n := 32) (by rfl))

end Cjr.Concurrent.Examples

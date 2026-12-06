import Cjr.Concurrent.Examples.Determinism.Recovery
import Cjr.Concurrent.Examples.Determinism.Consequences
import Cjr.Concurrent.Examples.Determinism.MainExit
import Cjr.Concurrent.Examples.Determinism.ThreadResults
import Cjr.Concurrent.Examples.Determinism.EmittedResults
import Cjr.Concurrent.Examples.Determinism.MemoryResults
import Cjr.Concurrent.Examples.Determinism.MultipleWaiters

namespace Cjr.Concurrent.Verification

theorem PartialOutcomes.deterministic (h : PartialOutcomes e none (· = o)) : Deterministic e := by
  have unique : ∀ x, Happens e x → x = o := by
    rintro x ⟨s,f,legal,eq⟩
    have ok := h s legal (by simp [Matches]) f
    cases result : runWithSeries s f e Exceptions.Examples.initial <;>
      simp_all [PartialResult,observe]
  exact fun _ _ a b => (unique _ a).trans (unique _ b).symm

theorem PartialOutcomes.timeouts (h : PartialOutcomes e (some sc) (fun _ => False))
    (legal : Legal sc) (fuel : Nat) : ∃ w, runWith sc fuel e Exceptions.Examples.initial = .timeout w := by
  have ok := h (fun _ => sc) (fun _ => legal) (by simp [Matches]) fuel
  rw [runWithSeries_constant] at ok
  cases result : runWith sc fuel e Exceptions.Examples.initial <;> simp_all [PartialResult]

end Cjr.Concurrent.Verification

namespace Cjr.Concurrent.Examples
open Verification

theorem directCapture_outcomes : Outcomes directCapture (· = .invalidCapture) :=
  rejected_capture _ (by decide)

theorem transitiveCapture_outcomes : Outcomes transitiveCapture (· = .invalidCapture) :=
  rejected_capture _ (by decide)

theorem nestedCapture_outcomes : Outcomes nestedCapture (· = .invalidCapture) :=
  rejected_capture _ (by decide)

theorem mainExit_deterministic : Deterministic mainExit := mainExit_partial.deterministic
theorem mainRaised_deterministic : Deterministic mainRaised := mainRaised_partial.deterministic

theorem mainExit_timeout (fuel : Nat) : ∃ w,
    runWith starveMain fuel mainExit Exceptions.Examples.initial = .timeout w :=
  mainExit_starved.timeouts (legalize_legal _) fuel

theorem mainRaised_timeout (fuel : Nat) : ∃ w,
    runWith starveMain fuel mainRaised Exceptions.Examples.initial = .timeout w :=
  mainRaised_starved.timeouts (legalize_legal _) fuel

/-- Each registered thread or mutex example returns its documented integer
whenever a legal execution has an observable outcome. -/
theorem registered_thread_results :
    ∀ row ∈ programs ++ mutexPrograms, ∀ o, Happens row.2.1 o →
      o = .returned (.lit (.int row.2.2.1)) := by
  have mainValue : ∀ o, Happens mainExit o → o = .returned (.lit (.int 7)) :=
    fun _ run => mainExit_deterministic _ _ run mainExit_returns
  have recovered : Outcomes sharedRecovery (· = .returned (.lit (.int 42))) :=
    recovery_outcomes 0 40 2
  simp only [programs, mutexPrograms, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' constructor
  all_goals intro o h
  all_goals first
    | exact mainValue o h
    | exact basic_outcomes.elim h
    | exact repeated_outcomes.elim h
    | exact nested_outcomes.elim h
    | exact failedRepeated_outcomes.elim h
    | exact failedFinally_outcomes.elim h
    | exact privateStacks_outcomes.elim h
    | exact snapshot_outcomes.elim h
    | exact immutableClosure_outcomes.elim h
    | exact returnedClosure_outcomes.elim h
    | exact returnedObject_outcomes.elim h
    | exact operandEffect_outcomes.elim h
    | exact operandThrow_outcomes.elim h
    | exact distinctFutures_outcomes.elim h
    | exact mutexCounter_outcomes.elim h
    | exact mutexNested_outcomes.elim h
    | exact distinctMutexes_outcomes.elim h
    | exact nonownerUnlock_outcomes.elim h
    | exact failedGuard_outcomes.elim h
    | exact failedCleanup_outcomes.elim h
    | exact multipleWaiters_outcomes.elim h
    | exact independent_outcomes.elim h
    | exact recovered.elim h

end Cjr.Concurrent.Examples

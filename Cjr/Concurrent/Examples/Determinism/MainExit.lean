import Cjr.Concurrent.Verification.CheckCyclic
import Cjr.Concurrent.Examples.Determinism.Common

namespace Cjr.Concurrent.Examples
open Verification

/-- The infinite child may starve main under the legal worker-first policy. -/
def starveMain := legalize (workerFirst 1)

theorem mainExit_partial : PartialOutcomes mainExit none (· = .returned (.lit (.int 7))) := by
  certify_invariant with rfl

theorem mainRaised_partial : PartialOutcomes mainRaised none (· = .raised ⟨0⟩) := by
  certify_invariant with rfl

theorem mainExit_starved : PartialOutcomes mainExit (some starveMain) (fun _ => False) := by
  certify_invariant with contradiction

theorem mainRaised_starved : PartialOutcomes mainRaised (some starveMain) (fun _ => False) := by
  certify_invariant with contradiction

theorem mainExit_returns : Happens mainExit (.returned (.lit (.int 7))) := by
  apply witness _ _ mainFirst 100
  replay_schedule

theorem mainRaised_raises : Happens mainRaised (.raised ⟨0⟩) := by
  apply witness _ _ mainFirst 100
  replay_schedule

end Cjr.Concurrent.Examples

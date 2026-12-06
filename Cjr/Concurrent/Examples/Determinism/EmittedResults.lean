import Cjr.Concurrent.Examples.Proofs.Emission
import Cjr.Concurrent.Verification.CheckOutcomes

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem nestedParameter_outcomes : Outcomes Emission.nestedParameter.body (· = .returned (.lit (.int 42))) := by
  certify_outcomes using Emission.nestedParameter_raceFree with rfl

theorem futureField_outcomes : Outcomes Emission.futureField.body (· = .returned (.lit (.int 42))) := by
  certify_outcomes using Emission.futureField_raceFree with rfl

theorem restoredPointer_outcomes : Outcomes Emission.restoredPointer.body (· = .returned (.lit (.int 42))) := by
  certify_outcomes using Emission.restoredPointer_raceFree with rfl

theorem recoveredFuture_outcomes : Outcomes Emission.recoveredFuture.body (· = .returned (.lit (.int 42))) := by
  certify_outcomes using Emission.recoveredFuture_raceFree with rfl

theorem lastWriter_outcomes : Outcomes Emission.lastWriter.body (fun o => o = .returned (.lit (.int 1)) ∨ o = .returned (.lit (.int 2))) := by
  certify_outcomes using Emission.lastWriter_raceFree with first | exact Or.inl rfl | exact Or.inr rfl

end Cjr.Concurrent.Examples

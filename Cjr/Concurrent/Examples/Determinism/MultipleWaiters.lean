import Cjr.Concurrent.Examples.Proofs.Threads
import Cjr.Concurrent.Verification.CheckOutcomes

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem multipleWaiters_outcomes : Outcomes multipleWaiters (· = .returned (.lit (.int 42))) := by
  certify_outcomes using multipleWaiters_raceFree with rfl

theorem independent_outcomes : Outcomes independent (· = .returned (.lit (.int 42))) := by
  certify_outcomes using independent_raceFree with rfl

end Cjr.Concurrent.Examples

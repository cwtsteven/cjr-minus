import Cjr.Concurrent.Verification.CheckOutcomes
import Cjr.Concurrent.Examples.Proofs.Recovery

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem recovery_outcomes (initial written increment : Int) :
    Outcomes (recovery initial written increment) (· = .returned (.lit (.int (written + increment)))) := by
  certify_outcomes using sharedRecovery_raceFree_forall initial written increment with rfl

end Cjr.Concurrent.Examples

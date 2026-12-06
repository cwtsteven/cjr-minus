import Cjr.Concurrent.Examples.Determinism.TransferLaw
import Cjr.Concurrent.Examples.Proofs.Transfer.Ordered

namespace Cjr.Concurrent.Examples
open Verification
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Transfer.ordered_outcomes (a b f g : Int) :
    Outcomes (Transfer.accounts false a b f g) (transferOutcomes false a b f g) := by
  certify_outcomes using Transfer.ordered_raceFree_forall a b f g with
    settle_transfer

end Cjr.Concurrent.Examples

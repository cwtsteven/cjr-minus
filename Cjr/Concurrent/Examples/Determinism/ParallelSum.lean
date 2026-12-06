import Cjr.Concurrent.Verification.CheckOutcomes
import Cjr.Concurrent.Examples.Proofs.ParallelSum

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem ParallelSum.joined_outcomes (l r a b c d : Int) :
    Outcomes (ParallelSum.sum false l r a b c d) (· = .returned (.lit (.int ((a+b)+(c+d))))) := by
  certify_outcomes using ParallelSum.joined_raceFree_forall l r a b c d with rfl

theorem ParallelSum.earlyRead_outcomes (l r a b c d : Int) :
    Outcomes (ParallelSum.sum true l r a b c d) (· = .race) := by
  certify_outcomes with rfl

end Cjr.Concurrent.Examples

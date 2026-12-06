import Cjr.Concurrent.Examples.Determinism.Common
import Cjr.Concurrent.Examples.Proofs.Tickets

namespace Cjr.Concurrent.Examples
open Verification
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Tickets.splitLock_outcomes (i d : Int) :
    Outcomes (Tickets.dispense true i d) (ticketOutcomes true i d) := by
  certify_outcomes using Tickets.splitLock_raceFree_forall i d with
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨rfl,rfl⟩)

end Cjr.Concurrent.Examples

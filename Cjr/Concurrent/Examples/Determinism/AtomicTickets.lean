import Cjr.Concurrent.Examples.Determinism.Common
import Cjr.Concurrent.Examples.Proofs.Tickets

namespace Cjr.Concurrent.Examples
open Verification
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Tickets.atomic_outcomes (i d : Int) :
    Outcomes (Tickets.dispense false i d) (ticketOutcomes false i d) := by
  certify_outcomes using Tickets.atomic_raceFree_forall i d with
    simp [ticketOutcomes, ticketTuple] <;> omega

end Cjr.Concurrent.Examples

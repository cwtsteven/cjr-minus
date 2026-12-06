import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Tickets.atomic_raceFree_forall (initial increment : Int) : RaceFree (Tickets.dispense false initial increment) := by
  apply raceFree_of_safe
  check_schedules (Tickets.dispense false initial increment)

theorem Tickets.atomic_raceFree : RaceFree Tickets.atomic :=
  Tickets.atomic_raceFree_forall 0 1

theorem Tickets.splitLock_raceFree_forall (initial increment : Int) : RaceFree (Tickets.dispense true initial increment) := by
  apply raceFree_of_safe
  check_schedules (Tickets.dispense true initial increment)

theorem Tickets.splitLock_raceFree : RaceFree Tickets.splitLock :=
  Tickets.splitLock_raceFree_forall 0 1

end Cjr.Concurrent.Examples

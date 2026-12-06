import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Transfer.ordered_raceFree_forall (initialA initialB forward backward : Int) : RaceFree (Transfer.accounts false initialA initialB forward backward) := by
  apply raceFree_of_safe
  check_schedules (Transfer.accounts false initialA initialB forward backward)

theorem Transfer.ordered_raceFree : RaceFree Transfer.ordered :=
  Transfer.ordered_raceFree_forall 10 10 3 1

end Cjr.Concurrent.Examples

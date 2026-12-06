import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Transfer.sourceFirst_raceFree_forall (initialA initialB forward backward : Int) : RaceFree (Transfer.accounts true initialA initialB forward backward) := by
  apply raceFree_of_safe
  check_schedules (Transfer.accounts true initialA initialB forward backward)

theorem Transfer.sourceFirst_raceFree : RaceFree Transfer.sourceFirst :=
  Transfer.sourceFirst_raceFree_forall 10 10 3 1

end Cjr.Concurrent.Examples

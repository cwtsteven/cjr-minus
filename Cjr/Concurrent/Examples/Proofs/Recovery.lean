import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem sharedRecovery_raceFree_forall (initial written increment : Int) : RaceFree (recovery initial written increment) := by
  apply raceFree_of_safe
  check_schedules (recovery initial written increment)

theorem sharedRecovery_raceFree : RaceFree sharedRecovery :=
  sharedRecovery_raceFree_forall 0 40 2

end Cjr.Concurrent.Examples

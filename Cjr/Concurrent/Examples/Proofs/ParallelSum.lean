import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem ParallelSum.joined_raceFree_forall (l r a b c d : Int) : RaceFree (ParallelSum.sum false l r a b c d) := by
  apply raceFree_of_safe
  check_schedules (ParallelSum.sum false l r a b c d)

theorem ParallelSum.joined_raceFree : RaceFree ParallelSum.joined :=
  ParallelSum.joined_raceFree_forall 0 0 1 2 3 4

end Cjr.Concurrent.Examples

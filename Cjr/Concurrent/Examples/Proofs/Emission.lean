import Cjr.Concurrent.Examples.RaceFreedom
import Cjr.Concurrent.Examples.Emission

namespace Cjr.Concurrent.Emission
open Examples (RaceFree raceFree_of_safe)

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem nestedParameter_raceFree : RaceFree Emission.nestedParameter.body := by
  apply raceFree_of_safe
  check_schedules Emission.nestedParameter.body

theorem futureField_raceFree : RaceFree Emission.futureField.body := by
  apply raceFree_of_safe
  check_schedules Emission.futureField.body

theorem restoredPointer_raceFree : RaceFree Emission.restoredPointer.body := by
  apply raceFree_of_safe
  check_schedules Emission.restoredPointer.body

theorem lastWriter_raceFree : RaceFree Emission.lastWriter.body := by
  apply raceFree_of_safe
  check_schedules Emission.lastWriter.body

theorem recoveredFuture_raceFree : RaceFree Emission.recoveredFuture.body := by
  apply raceFree_of_safe
  check_schedules Emission.recoveredFuture.body

theorem registered_emissions_raceFree : ∀ c ∈ cases, RaceFree c.body := by
  simp [cases, nestedParameter_raceFree, futureField_raceFree, restoredPointer_raceFree,
    lastWriter_raceFree, recoveredFuture_raceFree]

end Cjr.Concurrent.Emission

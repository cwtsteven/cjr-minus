import Cjr.Concurrent.Examples.RaceFreedom
import Cjr.Concurrent.Verification.CheckOutcomes

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem Memory.freeRead_outcomes : Outcomes Memory.freeRead (· = .race) := by
  certify_outcomes with rfl

theorem Memory.failedGetRead_outcomes : Outcomes Memory.failedGetRead (· = .unresolved) := by
  certify_outcomes with rfl

theorem racingWrites_outcomes : Outcomes racingWrites (· = .race) := by
  certify_outcomes with rfl

end Cjr.Concurrent.Examples

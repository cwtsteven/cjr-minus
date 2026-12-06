import Cjr.Concurrent.Examples.Proofs.Threads
import Cjr.Concurrent.Verification.CheckOutcomes

namespace Cjr.Concurrent.Examples
open Verification
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem basic_outcomes : Outcomes basic (· = .returned (.lit (.int 42))) := by
  certify_outcomes using basic_raceFree with rfl

theorem repeated_outcomes : Outcomes repeated (· = .returned (.lit (.int 84))) := by
  certify_outcomes using repeated_raceFree with rfl

theorem nested_outcomes : Outcomes nested (· = .returned (.lit (.int 42))) := by
  certify_outcomes using nested_raceFree with rfl

theorem failedRepeated_outcomes : Outcomes failedRepeated (· = .returned (.lit (.int 2))) := by
  certify_outcomes using failedRepeated_raceFree with rfl

theorem failedFinally_outcomes : Outcomes failedFinally (· = .returned (.lit (.int 1))) := by
  certify_outcomes using failedFinally_raceFree with rfl

theorem privateStacks_outcomes : Outcomes privateStacks (· = .returned (.lit (.int 14))) := by
  certify_outcomes using privateStacks_raceFree with rfl

theorem snapshot_outcomes : Outcomes snapshot (· = .returned (.lit (.int 7))) := by
  certify_outcomes using snapshot_raceFree with rfl

theorem immutableClosure_outcomes : Outcomes immutableClosure (· = .returned (.lit (.int 42))) := by
  certify_outcomes using immutableClosure_raceFree with rfl

theorem returnedClosure_outcomes : Outcomes returnedClosure (· = .returned (.lit (.int 42))) := by
  certify_outcomes using returnedClosure_raceFree with rfl

theorem returnedObject_outcomes : Outcomes returnedObject (· = .returned (.lit (.int 42))) := by
  certify_outcomes using returnedObject_raceFree with rfl

theorem operandEffect_outcomes : Outcomes operandEffect (· = .returned (.lit (.int 43))) := by
  certify_outcomes using operandEffect_raceFree with rfl

theorem operandThrow_outcomes : Outcomes operandThrow (· = .returned (.lit (.int 7))) := by
  certify_outcomes using operandThrow_raceFree with rfl

theorem distinctFutures_outcomes : Outcomes distinctFutures (· = .returned (.lit (.int 42))) := by
  certify_outcomes using distinctFutures_raceFree with rfl

theorem mutexCounter_outcomes : Outcomes mutexCounter (· = .returned (.lit (.int 42))) := by
  certify_outcomes using mutexCounter_raceFree with rfl

theorem mutexNested_outcomes : Outcomes mutexNested (· = .returned (.lit (.int 42))) := by
  certify_outcomes using mutexNested_raceFree with rfl

theorem distinctMutexes_outcomes : Outcomes distinctMutexes (· = .returned (.lit (.int 42))) := by
  certify_outcomes using distinctMutexes_raceFree with rfl

theorem nonownerUnlock_outcomes : Outcomes nonownerUnlock (· = .returned (.lit (.int 42))) := by
  certify_outcomes using nonownerUnlock_raceFree with rfl

theorem failedGuard_outcomes : Outcomes failedGuard (· = .returned (.lit (.int 1))) := by
  certify_outcomes using failedGuard_raceFree with rfl

theorem failedCleanup_outcomes : Outcomes failedCleanup (· = .returned (.lit (.int 42))) := by
  certify_outcomes using failedCleanup_raceFree with rfl

end Cjr.Concurrent.Examples

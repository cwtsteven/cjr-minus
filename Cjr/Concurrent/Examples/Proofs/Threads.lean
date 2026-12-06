import Cjr.Concurrent.Examples.Proofs.Recovery

namespace Cjr.Concurrent.Examples

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem basic_raceFree : RaceFree basic := spawn_get_int_raceFree 42

theorem repeated_raceFree : RaceFree repeated := by
  apply raceFree_of_safe
  check_schedules repeated

theorem nested_raceFree : RaceFree nested := by
  apply raceFree_of_safe
  check_schedules nested

theorem multipleWaiters_raceFree : RaceFree multipleWaiters := by
  apply raceFree_of_safe
  check_schedules multipleWaiters

theorem independent_raceFree : RaceFree independent := by
  apply raceFree_of_safe
  check_schedules independent

theorem failedRepeated_raceFree : RaceFree failedRepeated := by
  apply raceFree_of_safe
  check_schedules failedRepeated

theorem failedFinally_raceFree : RaceFree failedFinally := by
  apply raceFree_of_safe
  check_schedules failedFinally

theorem privateStacks_raceFree : RaceFree privateStacks := by
  apply raceFree_of_safe
  check_schedules privateStacks

theorem snapshot_raceFree : RaceFree snapshot := by
  apply raceFree_of_safe
  check_schedules snapshot

theorem immutableClosure_raceFree : RaceFree immutableClosure := by
  apply raceFree_of_safe
  check_schedules immutableClosure

theorem returnedClosure_raceFree : RaceFree returnedClosure := by
  apply raceFree_of_safe
  check_schedules returnedClosure

theorem returnedObject_raceFree : RaceFree returnedObject := by
  apply raceFree_of_safe
  check_schedules returnedObject

theorem operandEffect_raceFree : RaceFree operandEffect := by
  apply raceFree_of_safe
  check_schedules operandEffect

theorem operandThrow_raceFree : RaceFree operandThrow := by
  apply raceFree_of_safe
  check_schedules operandThrow

theorem mainExit_raceFree : RaceFree mainExit := by
  apply raceFree_of_safe
  check_schedules mainExit

theorem mainRaised_raceFree : RaceFree mainRaised := by
  apply raceFree_of_safe
  check_schedules mainRaised

theorem distinctFutures_raceFree : RaceFree distinctFutures := by
  apply raceFree_of_safe
  check_schedules distinctFutures

theorem mutexCounter_raceFree : RaceFree mutexCounter := by
  apply raceFree_of_safe
  check_schedules mutexCounter

theorem mutexNested_raceFree : RaceFree mutexNested := by
  apply raceFree_of_safe
  exact Verification.exhaustive_sound (n := 100) (by decide +kernel)

theorem distinctMutexes_raceFree : RaceFree distinctMutexes := by
  apply raceFree_of_safe
  check_schedules distinctMutexes

theorem nonownerUnlock_raceFree : RaceFree nonownerUnlock := by
  apply raceFree_of_safe
  check_schedules nonownerUnlock

theorem failedGuard_raceFree : RaceFree failedGuard := by
  apply raceFree_of_safe
  check_schedules failedGuard

theorem failedCleanup_raceFree : RaceFree failedCleanup := by
  apply raceFree_of_safe
  check_schedules failedCleanup

theorem directCapture_raceFree : RaceFree directCapture := by
  apply raceFree_of_safe
  check_schedules directCapture

theorem transitiveCapture_raceFree : RaceFree transitiveCapture := by
  apply raceFree_of_safe
  check_schedules transitiveCapture

theorem nestedCapture_raceFree : RaceFree nestedCapture := by
  apply raceFree_of_safe
  check_schedules nestedCapture

/-- Every entry in the two executable thread suites has a universal proof. -/
theorem registered_threads_raceFree :
    ∀ row ∈ programs ++ mutexPrograms, RaceFree row.2.1 := by
  simp [programs, mutexPrograms,
    basic_raceFree, repeated_raceFree, nested_raceFree,
    multipleWaiters_raceFree, independent_raceFree, failedRepeated_raceFree,
    failedFinally_raceFree, privateStacks_raceFree, snapshot_raceFree,
    immutableClosure_raceFree, returnedClosure_raceFree, returnedObject_raceFree,
    operandEffect_raceFree, operandThrow_raceFree, mainExit_raceFree,
    distinctFutures_raceFree, sharedRecovery_raceFree, mutexCounter_raceFree,
    mutexNested_raceFree, distinctMutexes_raceFree, nonownerUnlock_raceFree,
    failedGuard_raceFree, failedCleanup_raceFree]

end Cjr.Concurrent.Examples

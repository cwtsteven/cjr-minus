import Cjr.Syntax

namespace Cjr.Concurrent

structure ThreadId where
  id : Nat
  deriving Repr, BEq, DecidableEq

/-- A held mutex has one outstanding acquisition plus its owner's reentries. -/
inductive Mutex where
  | unlocked
  | held (owner : ThreadId) (reentries : Nat)
  deriving Repr, DecidableEq

namespace Mutex

/-- A competing thread must wait and retry. It leaves ownership unchanged. -/
def acquire (tid : ThreadId) : Mutex → Option Mutex
  | .unlocked => some (.held tid 0)
  | .held owner depth =>
    if tid = owner then some (.held owner (depth + 1)) else none

inductive UnlockError where
  | illegalSynchronizationState
  deriving Repr, DecidableEq

def release (tid : ThreadId) : Mutex → Except UnlockError Mutex
  | .unlocked => .error .illegalSynchronizationState
  | .held owner depth =>
    if tid = owner then
      match depth with
      | 0 => .ok .unlocked
      | n + 1 => .ok (.held owner n)
    else .error .illegalSynchronizationState

/-- Each successful acquisition can be undone by one matching release. -/
theorem release_after_acquire (h : acquire tid before = some after) :
    release tid after = .ok before := by
  cases before with
  | unlocked =>
    simp [acquire] at h
    subst after
    simp [release]
  | held owner n =>
    by_cases same : tid = owner
    · subst owner
      simp [acquire] at h
      subst after
      simp [release]
    · simp [acquire, same] at h

theorem competitor_waits (other : tid ≠ owner) (n : Nat) :
    acquire tid (.held owner n) = none := by simp [acquire, other]

theorem nonowner_release_fails (other : tid ≠ owner) (n : Nat) :
    release tid (.held owner n) = .error .illegalSynchronizationState := by
  simp [release, other]

theorem unlocked_release_fails (tid : ThreadId) :
    release tid .unlocked = .error .illegalSynchronizationState := rfl

theorem release_inner (owner : ThreadId) (n : Nat) :
    release owner (.held owner (n + 1)) = .ok (.held owner n) := by simp [release]

theorem release_final (owner : ThreadId) :
    release owner (.held owner 0) = .ok .unlocked := by simp [release]

end Mutex
end Cjr.Concurrent

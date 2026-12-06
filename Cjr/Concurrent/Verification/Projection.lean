import Cjr.Concurrent.Verification.Exhaustive

namespace Cjr.Concurrent.Verification

def shared (w : World) : World := {w with threads := []}

/-- Changes to the thread table are left-biased updates. -/
def Updates (old actual patch : World) : Prop :=
  shared actual = shared patch ∧ ∀ k, actual.threads.lookup k =
    (patch.threads.lookup k).or (old.threads.lookup k)

private theorem lookup_set (m : FMap ThreadId Thread) (a k : ThreadId) (v : Thread) :
    (m.insert a v).lookup k = if k = a then some v else m.lookup k := by
  split <;> simp_all [lookup_insert_other]

private theorem fresh_shared (h : fresh w = true) : fresh (shared w) = true := by
  simpa [fresh, shared, FMap.lookup] using (Bool.and_eq_true_iff.mp h).2

set_option maxHeartbeats 1000000 in
theorem advance_updates (h : advance w tid t = some n) :
    ∃ p, advance (shared w) tid t = some p ∧ Updates w n p := by
  unfold advance at h ⊢
  simp only [shared, loadThread] at *
  repeat' split at h
  all_goals simp_all only [Option.some.injEq, reduceCtorEq, Bool.and_eq_true,
    Bool.not_eq_true]
  all_goals subst n
  all_goals try have fresh' : fresh (shared w) = true := fresh_shared (And.right (by assumption))
  all_goals simp_all only [shared, ↓reduceIte, exists_eq_left',
    Option.some.injEq, true_and]
  all_goals try split <;> try contradiction
  all_goals try (refine ⟨_, rfl, ?_⟩)
  all_goals simp only [Updates, shared, localWorld, spawnWorld, publishWorld, observeWorld,
    blockWorld, waitMutexWorld, releaseWorld, acquireWorld, putThread, newMutexWorld, illegalUnlockWorld,
    lookup_set, true_and]
  all_goals intro k; repeat' split <;> simp_all [FMap.lookup]

def invalidLocal (w : World) (t : Thread) : Option (Loc × Race.Kind) := do
  let .running := t.status | none
  let .eval e := t.control | none
  Race.invalidRaw w.state e

def CheckAt (base : World) (h : List Race.Event) (tid : ThreadId) (t : Thread)
    (after : World → List Race.Event → Prop) : Prop :=
  invalidLocal base t = none ∧
  match advance base tid t with
  | none => True
  | some patch =>
    match eventFor base tid t h.length with
    | none => after patch h
    | some e => verdict h e = none ∧ after patch (e :: h)

def Accepts (P : World → List Race.Event → Prop) :
    Option (Except Diagnostic (World × List Race.Event)) → Prop
  | none => True
  | some (.error _) => False
  | some (.ok (w,h)) => P w h

theorem lift_check (found : w.threads.lookup tid = some t)
    (ok : CheckAt (shared w) h tid t (fun patch tr => ∀ n, Updates w n patch → P n tr)) :
    Accepts P (checkedStep h tid w) := by
  obtain ⟨valid, ok⟩ := ok
  have noInvalid : invalidAccess w tid = none := by
    simpa [invalidAccess, found, invalidLocal, shared] using valid
  have sameEvent : eventFor (shared w) tid t h.length = eventFor w tid t h.length := rfl
  unfold checkedStep step
  split
  · trivial
  simp only [noInvalid, found, Bind.bind, Option.bind] at *
  cases a : advance w tid t with
  | none => simp [Accepts]
  | some n =>
    obtain ⟨patch, ha, update⟩ := advance_updates a
    rw [ha, sameEvent] at ok
    cases ev : eventFor w tid t h.length with
    | none => simpa [ev, Accepts, *] using (show ∀ n, Updates w n patch → P n h by simpa [ev] using ok) n update
    | some e =>
      simp only [ev] at ok
      simp [ok.1, Accepts, ok.2 n update]

end Cjr.Concurrent.Verification

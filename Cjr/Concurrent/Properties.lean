import Cjr.Concurrent.Semantics
namespace Cjr.Concurrent
theorem advance_sound {w w' : World} {tid : ThreadId} {t : Thread}
    (h : advance w tid t = some w') : ThreadStep w tid t w' := by
  unfold advance at h
  repeat' (split at h)
  all_goals simp_all
  all_goals try subst w'
  all_goals first
    | exact .newMutex (by assumption) (by assumption) (by assumption)
    | exact .lock (by assumption) (by assumption) (by assumption) (by assumption)
    | solve_by_elim [ThreadStep.waitLock]
    | exact .retryLock (by assumption) (by assumption)
    | exact .unlock (by assumption) (by assumption) (by assumption) (by assumption)
    | exact .illegalUnlock (by assumption) (by assumption) (by assumption) (by assumption)
    | exact .spawn (by assumption) (by assumption) (And.left (by assumption)) (And.right (by assumption))
    | exact .local (by assumption) (Exceptions.step_sound (by assumption))
    | exact .block (by assumption) (by assumption) (by assumption)
    | exact .get (by assumption) (by assumption) (by assumption)
    | exact .wake (by assumption) (by assumption)
    | exact .publish (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)


theorem step_sound {w w' : World} {tid : ThreadId} (h : step tid w = some w') : Step w w' := by
  cases hm : mainResult w with
  | some result => simp [step, hm] at h
  | none =>
    simp only [step, hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    cases hl : w.threads.lookup tid with
    | none => simp [hl] at h
    | some t =>
      simp only [hl] at h
      exact .thread hm hl (advance_sound h)

theorem main_exit {result : Exceptions.Completion} (h : mainResult w = some result) (tid : ThreadId) :
    step tid w = none := by simp [step, h]

theorem no_step_after_main_exit {result : Exceptions.Completion}
    (h : mainResult w = some result) : ¬ Step w w' := by
  intro hs
  cases hs with
  | thread active _ _ => simp [h] at active

theorem spawn_child_stack_empty (w : World) (tid : ThreadId) (t : Thread) (body : Expr) :
    (spawnWorld w tid t body).threads.lookup ⟨w.nextThread⟩ =
      some {control := .eval body} := by simp [spawnWorld]

theorem spawn_future_pending (w : World) (tid : ThreadId) (t : Thread) (body : Expr) :
    (spawnWorld w tid t body).futures.lookup ⟨w.nextThread⟩ =
      some ⟨⟨w.nextThread⟩,none⟩ := by simp [spawnWorld]

theorem observe_preserves_future_table (w : World) (tid : ThreadId) (t : Thread) (result : Exceptions.Completion) :
    (observeWorld w tid t result).futures = w.futures := rfl

theorem block_preserves_continuation (w : World) (tid : ThreadId) (t : Thread) (fid : FutureId) :
    (blockWorld w tid t fid).threads.lookup tid = some {t with status := .waiting fid} := by
  simp [blockWorld, putThread]

theorem observe_same_exception (w : World) (tid : ThreadId) (t : Thread) (exn : ExceptionId) :
    (observeWorld w tid t (.raised exn)).threads.lookup tid =
      some {t with control := .complete (.raised exn), status := .running} := by
  simp [observeWorld, putThread]


 theorem lookup_erase_other {K V : Type} [DecidableEq K] (m : FMap K V) (removed wanted : K)
    (different : wanted ≠ removed) : (m.erase removed).lookup wanted = m.lookup wanted := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rcases p with ⟨a,v⟩
    by_cases hr : a = removed <;> by_cases hw : wanted = a <;>
      simp_all [FMap.erase, FMap.lookup, eq_comm]
 theorem lookup_insert_other {K V : Type} [DecidableEq K] (m : FMap K V) (key wanted : K) (v : V)
    (different : wanted ≠ key) : (m.insert key v).lookup wanted = m.lookup wanted := by
  simp [FMap.insert, FMap.lookup, different, lookup_erase_other]
 theorem local_keeps_other_stack (w : World) (tid other : ThreadId) (t : Thread) (c : Exceptions.Config)
    (different : other ≠ tid) : (localWorld w tid t c).threads.lookup other = w.threads.lookup other := by
  simp [localWorld, lookup_insert_other, different]
 theorem completed_future_stable (h : Step w w') (old : w.futures.lookup fid = some f)
    (completed : f.result = some result) : w'.futures.lookup fid = some f := by
  cases h with
  | thread active lookup proof =>
    cases proof with
    | «local» => exact old
    | newMutex | lock | waitLock | retryLock | unlock | illegalUnlock => exact old
    | block => exact old
    | get => exact old
    | wake => exact old
    | spawn running control safe unused =>
      have freshFuture : w.futures.lookup ⟨w.nextThread⟩ = none := by
        have parts : w.threads.lookup ⟨w.nextThread⟩ = none ∧ w.futures.lookup ⟨w.nextThread⟩ = none := by
          simpa [fresh] using unused
        exact parts.2
      have ne : fid ≠ ⟨w.nextThread⟩ := by
        intro same
        subst fid
        rw [old] at freshFuture
        contradiction
      simpa [spawnWorld, lookup_insert_other, ne] using old
    | publish running control empty child pending =>
      rename_i tid t outcome
      have ne : fid ≠ ⟨tid.id⟩ := by
        intro same
        subst fid
        have eq := Option.some.inj (old.symm.trans pending)
        rw [eq] at completed
        contradiction
      simpa [publishWorld, lookup_insert_other, ne] using old


theorem checkedStep_sound
    (h : checkedStep history tid w = some (.ok (next, trace))) : Step w next := by
  cases hs : step tid w <;> cases ht : w.threads.lookup tid <;>
    simp only [checkedStep, hs, ht] at h <;>
    repeat' split at h
  all_goals simp_all
  all_goals apply step_sound (tid := tid) <;> simp_all
  all_goals repeat' split at h
  all_goals simp_all

 theorem runTrace_done {scheduler : Scheduler} {fuel : Nat} {previous : ThreadId} {w last : World} {v : Val}
    (h : runTrace scheduler fuel previous w history = .done v last) :
    Steps w last ∧ mainResult last = some (.returned v) := by
  fun_induction runTrace scheduler fuel previous w history <;> simp_all
  all_goals first
    | exact .refl
    | exact .cons (checkedStep_sound (by assumption)) (And.left (by assumption))
 theorem runTrace_raised {scheduler : Scheduler} {fuel : Nat} {previous : ThreadId} {w last : World} {exn : ExceptionId}
    (h : runTrace scheduler fuel previous w history = .raised exn last) :
    Steps w last ∧ mainResult last = some (.raised exn) := by
  fun_induction runTrace scheduler fuel previous w history <;> simp_all
  all_goals first
    | exact .refl
    | exact .cons (checkedStep_sound (by assumption)) (And.left (by assumption))


/-- A failed-get edge is optional. A definite race survives even the larger
ordering; uncertainty means that precisely the smaller ordering has a race. -/
theorem verdict_race_iff :
    (∃ err, verdict history e = some (.raceError err)) ↔ Race.Races true history e := by
  have strong := Race.detect_correct (includeFailed := true) history e
  have weak := Race.detect_correct (includeFailed := false) history e
  have inclusion := Race.definite_implies_possible (history := history) (e := e)
  cases hw : Race.detect false history e <;> cases hs : Race.detect true history e <;>
    simp_all [verdict]

theorem verdict_unresolved_iff :
    (∃ err, verdict history e = some (.unresolvedOrdering err)) ↔
      Race.Races false history e ∧ ¬ Race.Races true history e := by
  have strong := Race.detect_correct (includeFailed := true) history e
  have weak := Race.detect_correct (includeFailed := false) history e
  cases hw : Race.detect false history e <;> cases hs : Race.detect true history e <;>
    simp_all [verdict]

/-- A trace prefix consists exclusively of accepted events. The ordinary
world relation is the projection that forgets diagnostics and history. -/
inductive PrefixSteps : World → List Race.Event → World → List Race.Event → Prop where
  | refl : PrefixSteps w h w h
  | cons (picked : checkedStep h tid w = some (.ok (next, trace)))
      (rest : PrefixSteps next trace last finalTrace) : PrefixSteps w h last finalTrace

theorem runTrace_stops_before_error
    (h : runTrace scheduler fuel previous w history = .diagnostic reason last) :
    ∃ tid trace, PrefixSteps w history last trace ∧ checkedStep trace tid last = some (.error reason) := by
  fun_induction runTrace scheduler fuel previous w history <;> simp_all
  all_goals first
    | exact ⟨_, _, .refl, by assumption⟩
    | (obtain ⟨tid, trace, steps, failed⟩ := (by assumption :
         ∃ tid trace, PrefixSteps _ _ last trace ∧ checkedStep trace tid last = some (.error reason))
       exact ⟨tid, trace, .cons (by assumption) steps, failed⟩)

theorem runWorld_done (h : runWorld scheduler fuel previous w = .done v last) :
    Steps w last ∧ mainResult last = some (.returned v) := runTrace_done h

theorem runWorld_raised (h : runWorld scheduler fuel previous w = .raised exn last) :
    Steps w last ∧ mainResult last = some (.raised exn) := runTrace_raised h

theorem completed_future_stable_steps (h : Steps w w') (old : w.futures.lookup fid = some f)
    (completed : f.result = some result) : w'.futures.lookup fid = some f := by
  induction h with
  | refl => exact old
  | cons hs _ ih => exact ih (completed_future_stable hs old completed)

theorem sequential_step_lifts (active : mainResult w = none) (lookup : w.threads.lookup tid = some t)
    (running : t.status = .running) (proof : Exceptions.Step (loadThread w t) c) :
    Step w (localWorld w tid t c) := .thread active lookup (.local running proof)

theorem runWith_done (h : runWith scheduler fuel e s = .done v last) :
    Steps (start e s) last ∧ mainResult last = some (.returned v) := by
  unfold runWith at h
  split at h
  · contradiction
  · split at h
    · exact runWorld_done h
    · contradiction

theorem runWith_raised (h : runWith scheduler fuel e s = .raised exn last) :
    Steps (start e s) last ∧ mainResult last = some (.raised exn) := by
  unfold runWith at h
  split at h
  · contradiction
  · split at h
    · exact runWorld_raised h
    · contradiction

theorem next_thread_monotone (h : Step w w') : w.nextThread ≤ w'.nextThread := by
  cases h with
  | thread _ _ proof =>
    cases proof <;> simp [localWorld, spawnWorld, blockWorld, waitMutexWorld, newMutexWorld, acquireWorld, releaseWorld, illegalUnlockWorld, observeWorld, putThread, publishWorld]

theorem spawn_requires_safe_body (status : t.status = .running) (control : t.control = .eval (.spawn body))
    (h : advance w tid t = some w') : Captures.stackFree body = true ∧ fresh w = true := by
  simp only [advance, status, control] at h
  split at h
  · simpa using (by assumption : (Captures.stackFree body && fresh w) = true)
  · contradiction

/-- A step by any other thread preserves the exact owner and nesting depth. -/
theorem other_thread_preserves_lock (h : ThreadStep w tid t w')
    (held : w.mutexes.lookup mid = some (.held owner n)) (other : tid ≠ owner) :
    w'.mutexes.lookup mid = some (.held owner n) := by
  cases h with
  | newMutex _ _ unused =>
    have ne : mid ≠ ⟨w.nextMutex⟩ := by intro eq; rw [eq, unused] at held; contradiction
    simpa [newMutexWorld, lookup_insert_other, ne, observeWorld, putThread] using held
  | lock running control lookup acquired =>
    rename_i m next key body
    by_cases eq : mid = key
    · subst key
      rw [held] at lookup
      cases lookup
      simp [Mutex.acquire, other] at acquired
    · simpa [acquireWorld, lookup_insert_other, ne_eq, eq, putThread] using held
  | unlock running control lookup released =>
    rename_i m key next
    by_cases eq : mid = key
    · subst key
      rw [held] at lookup
      cases lookup
      simp [Mutex.release, other] at released
    · simpa [releaseWorld, lookup_insert_other, ne_eq, eq, observeWorld, putThread] using held
  | _ => exact held

theorem synchronized_registers_one_unlock (t : Thread) (mid : MutexId) (body : Expr) :
    (acquiredThread t mid (some body)).frames =
      .ensure (some (.unlockE (.val (.lit (.mutex mid))))) :: t.frames := rfl

/-- Normal return and throw both consume the guard and run precisely its saved unlock.
The ordinary finally rules then resume or replace the pending completion. -/
theorem synchronized_cleanup (t : Thread) (mid : MutexId) (body : Expr)
    (pending : Exceptions.Completion) (s : State) :
    Exceptions.Step ⟨.complete pending, (acquiredThread t mid (some body)).frames, s⟩
      ⟨.eval (.unlockE (.val (.lit (.mutex mid)))), .finally pending :: t.frames, s⟩ :=
  Exceptions.Step.ensure

end Cjr.Concurrent

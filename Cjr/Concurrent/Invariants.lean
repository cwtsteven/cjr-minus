import Cjr.Concurrent.Properties

namespace Cjr.Concurrent

/-- Embed the complete local configuration, including its private stack and pending cleanup. -/
def solo (c : Exceptions.Config) : World :=
  {state := {c.state with stack := []},
   threads := [(⟨0⟩, {control := c.control, frames := c.frames, stack := c.state.stack})]}

theorem solo_step (h : Exceptions.Step c d) : Step (solo c) (solo d) := by
  let t : Thread := {control := c.control, frames := c.frames, stack := c.state.stack}
  have loaded : loadThread (solo c) t = c := by cases c; rfl
  have active : mainResult (solo c) = none := by cases h <;> rfl
  have lifted := sequential_step_lifts (tid := ⟨0⟩) (t := t) active (by rfl) (by rfl)
    (loaded ▸ h : Exceptions.Step (loadThread (solo c) t) d)
  exact lifted

theorem solo_steps (h : Exceptions.Steps c d) : Steps (solo c) (solo d) := by
  induction h with
  | refl => exact .refl
  | cons hs _ ih => exact .cons (solo_step hs) ih

theorem sequential_done_embeds (h : Exceptions.run fuel e s = .done v final) :
    Steps (start e s) (solo ⟨.complete (.returned v), [], final⟩) :=
  solo_steps (Exceptions.run_done h)

theorem sequential_raised_embeds (h : Exceptions.run fuel e s = .raised exn final) :
    Steps (start e s) (solo ⟨.complete (.raised exn), [], final⟩) :=
  solo_steps (Exceptions.run_raised h)

/-- Every allocated thread, future and mutex is below its next allocation counter.
Future keys agree with producer identities; shared state never holds a private stack. -/
def IdentityWF (w : World) : Prop :=
  w.state.stack = [] ∧ (w.threads.lookup ⟨0⟩).isSome ∧
  (∀ k t, w.threads.lookup k = some t → k.id < w.nextThread) ∧
  (∀ k f, w.futures.lookup k = some f → k.id < w.nextThread ∧ f.thread.id = k.id ∧ (w.threads.lookup f.thread).isSome) ∧
  (∀ k m, w.mutexes.lookup k = some m → k.id < w.nextMutex)

theorem start_identityWF (e : Expr) (s : State) : IdentityWF (start e s) := by
  simp [IdentityWF, start, FMap.lookup]

private theorem lookup_update [DecidableEq K] (table : FMap K V) (key wanted : K) (v : V) :
    (table.insert key v).lookup wanted = if wanted = key then some v else table.lookup wanted := by
  split <;> simp_all [lookup_insert_other]

theorem step_identityWF (h : Step w next) (wf : IdentityWF w) : IdentityWF next := by
  obtain ⟨stack, main, threads, futures, locks⟩ := wf
  cases h with
  | thread _ lookup rule =>
    have allocated := threads _ _ lookup
    cases rule <;>
      simp only [IdentityWF, localWorld, spawnWorld, publishWorld, blockWorld, waitMutexWorld,
        observeWorld, newMutexWorld, acquireWorld, releaseWorld, illegalUnlockWorld, putThread,
        lookup_update] <;>
      grind

theorem reachable_identityWF (h : Steps (start e s) w) : IdentityWF w := by
  suffices ∀ {a b}, Steps a b → IdentityWF a → IdentityWF b from
    this h (start_identityWF e s)
  intro a b steps wf
  induction steps with
  | refl => exact wf
  | cons hs _ ih => exact ih (step_identityWF hs wf)

theorem reachable_fresh (h : Steps (start e s) w) :
    fresh w = true ∧ w.mutexes.lookup ⟨w.nextMutex⟩ = none := by
  obtain ⟨_, _, threads, futures, locks⟩ := reachable_identityWF h
  simp [fresh, Option.eq_none_iff_forall_ne_some]
  grind

/-- Program order is sufficient on every prefix consisting of one thread. -/
theorem single_thread_no_diagnostic
    (only : ∀ prior ∈ history, prior.thread = event.thread) : verdict history event = none := by
  have noRace : ¬ Race.Races false history event := by
    rintro ⟨p, hp, different, _⟩
    exact different (only p hp)
  have safe := mt (Race.detect_correct (includeFailed := false) history event).mp noRace
  cases h : Race.detect false history event <;> simp_all [verdict]

/-- Characterize the two no-enabled-thread outcomes at the reached world. -/
theorem runTrace_deadlock (h : runTrace scheduler fuel previous w history = .deadlock last) :
    Steps w last ∧ mainResult last = none ∧ enabled last = [] ∧ blockedOnly last = true := by
  fun_induction runTrace scheduler fuel previous w history <;> simp_all
  all_goals first | exact .refl | exact .cons (checkedStep_sound (by assumption)) (And.left (by assumption))

theorem runTrace_stuck (h : runTrace scheduler fuel previous w history = .stuck last) :
    Steps w last ∧ mainResult last = none ∧ enabled last = [] ∧ blockedOnly last = false := by
  fun_induction runTrace scheduler fuel previous w history <;> simp_all
  all_goals first | exact .refl | exact .cons (checkedStep_sound (by assumption)) (And.left (by assumption))

end Cjr.Concurrent

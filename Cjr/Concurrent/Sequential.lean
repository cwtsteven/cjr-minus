import Cjr.Concurrent.Invariants
namespace Cjr.Concurrent

private theorem solo_exec {c d : Exceptions.Config} (h : Exceptions.step c = some d) :
    step ⟨0⟩ (solo c) = some (solo d) := by
  rcases c with ⟨ctrl, fs, s⟩
  let t : Thread := {control := ctrl, frames := fs, stack := s.stack}
  have hl : loadThread (solo ⟨ctrl, fs, s⟩) t = ⟨ctrl, fs, s⟩ := rfl
  have active : mainResult (solo ⟨ctrl, fs, s⟩) = none := by cases Exceptions.step_sound h <;> rfl
  simp only [step, active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  change advance (solo ⟨ctrl, fs, s⟩) ⟨0⟩ t = some (solo d)
  unfold advance
  simp only [show t.status = .running from rfl, show t.control = ctrl from rfl, show t.frames = fs from rfl]
  split
  all_goals first
    | (change none = some d at h; contradiction)
    | (change some _ = none at active; contradiction)
    | (rw [hl, h]; rfl)

private theorem solo_validRaw (h : Exceptions.step c = some d) : invalidAccess (solo c) ⟨0⟩ = none := by
  rcases c with ⟨ctrl, fs, s⟩
  cases ctrl with
  | complete => rfl
  | eval e =>
    change Race.invalidRaw {s with stack := []} e = none
    unfold Race.invalidRaw
    split
    all_goals first | (split <;> try rfl) | rfl
    all_goals rename_i absent
    all_goals simp only [Option.isNone_iff_eq_none] at absent
    all_goals
      unfold Exceptions.step at h
      unfold baseStep at h
      simp only [absent] at h
      contradiction

private def MainOnly (history : List Race.Event) := ∀ p ∈ history, p.thread = ⟨0⟩

private theorem eventFor_thread (h : eventFor w tid t serial = some e) : e.thread = tid := by
  unfold eventFor at h
  repeat' split at h
  all_goals simp_all
  all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  all_goals grind

private theorem solo_checked (h : Exceptions.step c = some d) (only : MainOnly history) :
    ∃ next, checkedStep history ⟨0⟩ (solo c) = some (.ok (solo d, next)) ∧ MainOnly next := by
  have active : mainResult (solo c) = none := by cases Exceptions.step_sound h <;> rfl
  rcases c with ⟨ctrl, fs, s⟩
  simp only [checkedStep, active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    solo_validRaw h, solo_exec h]
  let t : Thread := {control := ctrl, frames := fs, stack := s.stack}
  change ∃ next, (match eventFor (solo ⟨ctrl,fs,s⟩) ⟨0⟩ t history.length with
    | none => some (Except.ok (ε := Diagnostic) (solo d, history))
    | some e => match verdict history e with
      | some err => some (.error err)
      | none => some (.ok (solo d, e :: history))) = some (.ok (solo d, next)) ∧ MainOnly next
  split
  · exact ⟨history, rfl, only⟩
  · rename_i e he
    have who := eventFor_thread he
    have ok := single_thread_no_diagnostic (fun p hp => (only p hp).trans who.symm)
    exact ⟨e :: history, by simp [ok], by simpa [MainOnly, who] using only⟩

private def completed : Exceptions.RunResult → Option (Exceptions.Completion × State)
  | .done v s => some (.returned v, s)
  | .raised exn s => some (.raised exn, s)
  | _ => none

private def soloResult (r : Exceptions.Completion) (s : State) : RunResult :=
  match r with
  | .returned v => .done v (solo ⟨.complete r, [], s⟩)
  | .raised exn => .raised exn (solo ⟨.complete r, [], s⟩)

private theorem run_solo (schedule : ∀ prev, scheduler prev [⟨0⟩] = ⟨0⟩)
    (only : MainOnly history) (h : completed (Exceptions.runConfig fuel c) = some (r, s)) :
    runTrace scheduler fuel previous (solo c) history = soloResult r s := by
  induction fuel generalizing c history previous with
  | zero =>
    unfold Exceptions.runConfig at h
    split at h <;> simp_all [completed]
    all_goals obtain ⟨rfl, rfl⟩ := h; rfl
  | succ fuel ih =>
    unfold Exceptions.runConfig at h
    split at h
    · simp [completed] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · simp [completed] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · contradiction
    · rename_i config _ _ n eq _ _
      cases Nat.succ.inj eq
      split at h
      · contradiction
      · rename_i d hd
        obtain ⟨trace, accepted, stillOnly⟩ := solo_checked hd only
        have active : mainResult (solo config) = none := by cases Exceptions.step_sound hd <;> rfl
        have choices : enabled (solo config) = [⟨0⟩] := by
          unfold enabled
          rw [active]
          rw [show (solo config).threads.map Prod.fst = [(⟨0⟩ : ThreadId)] from rfl]
          simp [List.filter, solo_exec hd]
        simpa [runTrace, active, choices, schedule, accepted] using
          (ih (previous := ⟨0⟩) stillOnly h)

/-- Both interpreters use the same fuel on terminating, capture-admissible
sequential programs. The conclusion retains the exact resulting local state. -/
theorem runWith_sequential_done (schedule : ∀ prev, scheduler prev [⟨0⟩] = ⟨0⟩)
    (admissible : Captures.check e = []) (h : Exceptions.run fuel e s = .done v final) :
    runWith scheduler fuel e s = .done v (solo ⟨.complete (.returned v), [], final⟩) := by
  unfold Exceptions.run at h
  split at h
  · rename_i valid
    simp [runWith, valid, admissible, runWorld]
    apply run_solo (r := .returned v) (c := Exceptions.start e s) schedule (by simp [MainOnly])
    simp [h, completed]
  · contradiction

theorem runWith_sequential_raised (schedule : ∀ prev, scheduler prev [⟨0⟩] = ⟨0⟩)
    (admissible : Captures.check e = []) (h : Exceptions.run fuel e s = .raised exn final) :
    runWith scheduler fuel e s = .raised exn (solo ⟨.complete (.raised exn), [], final⟩) := by
  unfold Exceptions.run at h
  split at h
  · rename_i valid
    simp [runWith, valid, admissible, runWorld]
    apply run_solo (r := .raised exn) (c := Exceptions.start e s) schedule (by simp [MainOnly])
    simp [h, completed]
  · contradiction


theorem roundRobin_single (previous only : ThreadId) : roundRobin previous [only] = only := by
  unfold roundRobin
  by_cases later : previous.id < only.id <;> simp [later, smallest]

theorem run_sequential_done (admissible : Captures.check e = [])
    (h : Exceptions.run fuel e s = .done value final) :
    run fuel e s = .done value (solo ⟨.complete (.returned value), [], final⟩) :=
  runWith_sequential_done (fun prev => roundRobin_single prev _) admissible h

theorem run_sequential_raised (admissible : Captures.check e = [])
    (h : Exceptions.run fuel e s = .raised exn final) :
    run fuel e s = .raised exn (solo ⟨.complete (.raised exn), [], final⟩) :=
  runWith_sequential_raised (fun prev => roundRobin_single prev _) admissible h

end Cjr.Concurrent

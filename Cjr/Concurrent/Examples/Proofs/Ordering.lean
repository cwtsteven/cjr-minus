import Cjr.Concurrent.Examples.RaceFreedom

namespace Cjr.Concurrent.Examples

def recordStepEvent (w : World) (tid : ThreadId) (t : Thread) (h : List Race.Event) :=
  match eventFor w tid t h.length with
  | none => h
  | some e => e :: h

/-- A prefix of ordinary machine steps, recording events without consulting the
race detector. Only successfully executed operations appear in the prefix. -/
inductive MachinePrefix : World → List Race.Event → World → List Race.Event → Prop where
  | start : MachinePrefix w h w h
  | append (past : MachinePrefix first initial w h)
      (thread : w.threads.lookup tid = some t) (valid : invalidAccess w tid = none)
      (next : step tid w = some n) : MachinePrefix first initial n (recordStepEvent w tid t h)

private theorem main_active (next : step tid w = some n) : mainResult w = none := by
  cases v : mainResult w <;> simp_all [step]

private theorem no_race (safe : RaceFree e s) (past : PrefixSteps (start e s) [] w h)
    (thread : w.threads.lookup tid = some t) (valid : invalidAccess w tid = none)
    (next : step tid w = some n) (emits : eventFor w tid t h.length = some event) :
    ¬ Race.Races false h event := by
  intro unordered
  by_cases definite : Race.Races true h event
  · obtain ⟨err, diag⟩ := verdict_race_iff.mpr definite
    apply (safe (tid := tid) (err := err) past).1
    simp [checkedStep, main_active next, valid, next, thread, emits, diag]
  · obtain ⟨err, diag⟩ := verdict_unresolved_iff.mpr ⟨unordered, definite⟩
    apply (safe (tid := tid) (err := err) past).2
    simp [checkedStep, main_active next, valid, next, thread, emits, diag]

private theorem append_checked (past : PrefixSteps a ha b hb)
    (one : checkedStep hb tid b = some (.ok (c,hc))) : PrefixSteps a ha c hc := by
  induction past with
  | refl => exact .cons one .refl
  | cons first _ ih => exact .cons first (ih one)

/-- The monitor accepts every ordinary prefix of a race-free program. -/
theorem RaceFree.accepts_prefix (safe : RaceFree e s) (past : MachinePrefix (start e s) [] w h) :
    PrefixSteps (start e s) [] w h := by
  induction past with
  | start => exact .refl
  | append _ thread valid next ih =>
    rename_i w0 h0 tid t nw prev
    apply append_checked ih (tid := tid)
    unfold recordStepEvent
    split
    · simp [checkedStep, main_active next, *]
    · rename_i event emits
      have ordered := no_race safe ih thread valid next emits
      have hd : Race.detect false h0 event = none := by
        cases hd : Race.detect false h0 event with
        | none => rfl
        | some x => exact False.elim (ordered ((Race.detect_correct _ _).mp (by simp [hd])))
      simp [checkedStep, main_active next, valid, next, thread, emits, verdict, hd]

/-- In every ordinary execution, a conflicting cross-thread pair has a
happens-before path even when failed gets supply no synchronization edge. -/
theorem RaceFree.orders_conflicts (safe : RaceFree e s) (past : MachinePrefix (start e s) [] w h)
    (thread : w.threads.lookup tid = some t) (valid : invalidAccess w tid = none)
    (next : step tid w = some n) (emits : eventFor w tid t h.length = some event)
    (prior : p ∈ h) (other : p.thread ≠ event.thread)
    (first : a ∈ p.accesses) (second : b ∈ event.accesses) (conflict : Race.conflicts a b = true) :
    Race.HB false h p event := by
  apply Classical.byContradiction
  intro unordered
  exact no_race safe (safe.accepts_prefix past) thread valid next emits
    ⟨p, prior, other, unordered, a, first, b, second, conflict⟩

end Cjr.Concurrent.Examples

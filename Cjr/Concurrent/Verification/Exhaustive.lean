import Cjr.Concurrent.Properties

namespace Cjr.Concurrent.Verification

/-- Safety after any successful prefix, including the attempt immediately
after that prefix. Every diagnostic is excluded. Thread choices range over all identifiers. -/
def SafeFrom (w : World) (history : List Race.Event) : Prop :=
  ∀ ⦃last h tid err⦄, PrefixSteps w history last h →
    checkedStep h tid last ≠ some (.error err)

private theorem lookup_absent {m : FMap ThreadId Thread} (h : tid ∉ m.map Prod.fst) :
    m.lookup tid = none := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [FMap.lookup, h.1, ih h.2]

private theorem check_absent (h : tid ∉ w.threads.map Prod.fst) :
    checkedStep history tid w = none := by
  have absent := lookup_absent h
  unfold checkedStep
  split <;> simp [invalidAccess, step, *]

/-- A positive result certifies the entire execution tree. At depth zero a
successful successor causes failure, so a fuel cutoff can never certify safety.
Reject unresolved orderings as well as definite races. -/
def exhaustive (depth : Nat) (w : World) (h : List Race.Event) : Bool :=
  (w.threads.map Prod.fst).all fun tid =>
    match checkedStep h tid w with
    | none => true
    | some (.error _) => false
    | some (.ok (next, trace)) =>
      match depth with
      | 0 => false
      | n+1 => exhaustive n next trace
termination_by structural depth

theorem exhaustive_sound (ok : exhaustive n w h = true) : SafeFrom w h := by
  induction n generalizing w h with
  | zero =>
    intro last trace tid err pre
    rw [exhaustive, List.all_eq_true] at ok
    cases pre with
    | refl =>
      by_cases member : tid ∈ w.threads.map Prod.fst
      · intro bad
        simpa [bad] using ok tid member
      · simp [check_absent member]
    | cons good tail =>
      rename_i choice next events
      by_cases member : choice ∈ w.threads.map Prod.fst
      · simpa [good] using ok _ member
      · simp [check_absent member] at good
  | succ n ih =>
    intro last trace tid err pre
    rw [exhaustive, List.all_eq_true] at ok
    cases pre with
    | refl =>
      by_cases member : tid ∈ w.threads.map Prod.fst
      · intro bad
        simpa [bad] using ok tid member
      · simp [check_absent member]
    | cons good rest =>
      rename_i choice next events
      by_cases member : choice ∈ w.threads.map Prod.fst
      · exact ih (by simpa [good] using ok _ member) rest
      · simp [check_absent member] at good

end Cjr.Concurrent.Verification

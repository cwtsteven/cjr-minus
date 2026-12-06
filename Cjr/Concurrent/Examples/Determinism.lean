import Cjr.Concurrent.Examples.Determinism.AtomicTickets
import Cjr.Concurrent.Examples.Determinism.SplitTickets
import Cjr.Concurrent.Examples.Determinism.OrderedTransfer
import Cjr.Concurrent.Examples.Determinism.SourceFirstTransfer
import Cjr.Concurrent.Examples.Determinism.ParallelSum
import Cjr.Concurrent.Examples.Determinism.Recovery
import Cjr.Concurrent.Examples.Determinism.Witnesses
import Cjr.Concurrent.Examples.Determinism.Focused

namespace Cjr.Concurrent.Examples
open Verification

/-- A complete outcome specification, including realizability of every alternative. -/
theorem Tickets.happens_iff (split : Bool) (i d : Int) (o : Outcome) :
    Happens (Tickets.dispense split i d) o ↔ ticketOutcomes split i d o := by
  constructor
  · cases split
    · exact (Tickets.atomic_outcomes i d).elim
    · exact (Tickets.splitLock_outcomes i d).elim
  · obtain ⟨forward, reverse⟩ := tickets_serial_orders split i d
    rintro (rfl | rfl | ⟨rfl,rfl⟩)
    · exact forward
    · exact reverse
    · exact tickets_duplicate i d

theorem Tickets.deterministic_iff (split : Bool) (i d : Int) :
    Deterministic (Tickets.dispense split i d) ↔ d = 0 := by
  constructor
  · intro det
    by_cases eq : d = 0
    · exact eq
    · exact False.elim (tickets_nondeterministic split i d eq det)
  · rintro rfl
    have unique : ∀ o, Happens (Tickets.dispense split i 0) o → o = .returned (ticketTuple i i i) := by
      intro o h
      rcases (Tickets.happens_iff split i 0 o).mp h with h | h | ⟨_,h⟩ <;> simpa using h
    exact fun _ _ x y => (unique _ x).trans (unique _ y).symm

/-- The final counter is the third component of the dispenser result. -/
def Tickets.finalCounter : Outcome → Option Int
  | .returned (.struct [_, _, .lit (.int n)]) => some n
  | _ => none

theorem Tickets.final_counter_deterministic_iff (split : Bool) (i d : Int) :
    DeterministicUnder (Tickets.dispense split i d) Tickets.finalCounter ↔ split = false ∨ d = 0 := by
  constructor
  · intro det
    cases split with
    | false => exact Or.inl rfl
    | true =>
      right
      have eq := det _ _ (tickets_serial_orders true i d).1 (tickets_duplicate i d)
      change some (i+d+d) = some (i+d) at eq
      have := Option.some.inj eq
      omega
  · rintro (rfl | rfl)
    · have unique : ∀ o, Happens (Tickets.dispense false i d) o →
          Tickets.finalCounter o = some (i+d+d) := by
        intro o h
        rcases (Tickets.happens_iff ..).mp h with rfl | rfl | ⟨bad,_⟩
        · rfl
        · rfl
        · cases bad
      exact fun _ _ x y => (unique _ x).trans (unique _ y).symm
    · exact ((Tickets.deterministic_iff split i 0).mpr rfl).under _

theorem Transfer.happens_iff (policy : Bool) (a b f g : Int) (o : Outcome) :
    Happens (Transfer.accounts policy a b f g) o ↔ transferOutcomes policy a b f g o := by
  constructor
  · cases policy
    · exact (Transfer.ordered_outcomes a b f g).elim
    · exact (Transfer.sourceFirst_outcomes a b f g).elim
  · rintro (rfl | ⟨rfl,rfl⟩)
    · exact transfer_serial_result policy a b f g
    · exact transfer_deadlock a b f g

theorem Transfer.returned_balances (h : Happens (Transfer.accounts policy a b f g) (.returned v)) :
    v = balances a b f g := by
  rcases (Transfer.happens_iff ..).mp h with eq | ⟨_,eq⟩
  · exact Outcome.returned.inj eq
  · cases eq

theorem Transfer.ordered_deterministic (a b f g : Int) :
    Deterministic (Transfer.accounts false a b f g) :=
  deterministic_of_single ((Transfer.ordered_outcomes a b f g).weaken
    (fun _ h => by simpa [transferOutcomes] using h))

theorem Transfer.deterministic_iff (sourceFirst : Bool) (a b f g : Int) :
    Deterministic (Transfer.accounts sourceFirst a b f g) ↔ sourceFirst = false := by
  cases sourceFirst <;> simp [Transfer.ordered_deterministic, Transfer.sourceFirst_nondeterministic]

theorem ParallelSum.joined_deterministic (l r a b c d : Int) :
    Deterministic (ParallelSum.sum false l r a b c d) :=
  deterministic_of_single (ParallelSum.joined_outcomes ..)

theorem ParallelSum.earlyRead_deterministic (l r a b c d : Int) :
    Deterministic (ParallelSum.sum true l r a b c d) :=
  deterministic_of_single (ParallelSum.earlyRead_outcomes ..)

theorem recovery_deterministic (i w n : Int) : Deterministic (recovery i w n) :=
  deterministic_of_single (recovery_outcomes ..)

end Cjr.Concurrent.Examples

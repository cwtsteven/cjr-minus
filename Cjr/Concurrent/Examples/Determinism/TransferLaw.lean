import Cjr.Concurrent.Examples.Determinism.Common

namespace Cjr.Concurrent.Examples
open Verification

/-- Serializing the reverse transfer first yields the same account balances. -/
theorem transfers_commute (a b f g : Int) :
    Val.struct [.lit (.int (a+g-f)), .lit (.int (b-g+f))] = balances a b f g := by
  have left : a+g-f = a-f+g := by omega
  have right : b-g+f = b+f-g := by omega
  rw [left,right]
  rfl

macro "settle_transfer" : tactic =>
  `(tactic| first
    | exact Or.inl rfl
    | exact Or.inl (congrArg Outcome.returned (transfers_commute _ _ _ _))
    | exact Or.inr ⟨rfl,rfl⟩)

end Cjr.Concurrent.Examples

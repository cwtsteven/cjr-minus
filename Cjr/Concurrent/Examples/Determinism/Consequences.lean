import Cjr.Concurrent.Verification.Outcomes

namespace Cjr.Concurrent.Verification

/-- Observe just a selected part of a terminal result. -/
def DeterministicUnder (e : Expr) (view : Outcome → α) : Prop :=
  ∀ a b, Happens e a → Happens e b → view a = view b

theorem Deterministic.under (h : Deterministic e) (view : Outcome → α) :
    DeterministicUnder e view := fun _ _ x y => congrArg view (h _ _ x y)

theorem Outcomes.with_sufficient_fuel (h : Outcomes e P) :
    ∃ n, ∀ sc, LegalSeries sc → ∀ fuel ≥ n, ∃ o,
      observe (runWithSeries sc fuel e Exceptions.Examples.initial) = some o ∧ P o := by
  obtain ⟨n,safe⟩ := h
  refine ⟨n,?_⟩
  intro sc legal fuel enough
  have ok := safe sc legal fuel
  cases result : runWithSeries sc fuel e Exceptions.Examples.initial <;>
    simp_all [Allowed,observe] <;> omega

/-- Specialize an arbitrary-interleaving certificate to the executable scheduler API. -/
theorem Outcomes.runner (h : Outcomes e P) :
    ∃ bound, ∀ sc, Legal sc → ∀ fuel, Allowed P bound fuel
      (runWith sc fuel e Exceptions.Examples.initial) := by
  obtain ⟨bound,all⟩ := h
  exact ⟨bound,fun sc legal fuel => by simpa using all (fun _ => sc) (fun _ => legal) fuel⟩

theorem Outcomes.weaken (h : Outcomes e P) (implies : ∀ o, P o → Q o) : Outcomes e Q := by
  obtain ⟨n,safe⟩ := h
  refine ⟨n,?_⟩
  intro sc legal fuel
  have ok := safe sc legal fuel
  unfold Allowed at *
  split at ok <;> simp_all

/-- An ill-scoped capture is rejected before any scheduling decision. -/
theorem rejected_capture (e : Expr) (bad : (Captures.check e).isEmpty = false) :
    Outcomes e (· = .invalidCapture) := by
  refine ⟨0,?_⟩
  intro sc _ fuel
  cases chk : Captures.check e <;> simp_all [runWithSeries,Allowed,observe,
    show Exceptions.validDeclarations Exceptions.Examples.initial.exceptionTypes = true by decide]

end Cjr.Concurrent.Verification

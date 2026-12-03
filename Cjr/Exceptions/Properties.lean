import Cjr.Exceptions.Semantics

namespace Cjr.Exceptions
private theorem valid_try {hs : List Catch} {cleanup : Option Expr}
    (h : hs = [] → cleanup ≠ none) : hs ≠ [] ∨ cleanup ≠ none := by
  cases hs with
  | nil => exact .inr (h rfl)
  | cons => exact .inl (by simp)

/-- Each executable transition has a derivation in the independent rules. -/
theorem step_sound {c d : Config} (h : step c = some d) : Step c d := by
  unfold step at h
  repeat' (first | split at h | (simp only [Option.bind] at h; split at h))
  all_goals simp_all
  all_goals try subst d
  all_goals first
    | exact .value
    | exact .throwOperand
    | exact .resume
    | exact .unwind
    | exact .throwRaised
    | exact .tryReturn
    | exact .ensure
    | exact .finallyReturn
    | exact .finallyRaise
    | exact .raise (by assumption)
    | exact .core (by assumption)
    | exact .newException (And.left (by assumption)) (And.right (by assumption))
    | exact .enterTry (valid_try (And.left (by assumption))) (And.right (by assumption))
    | exact .caught (by assumption) (by assumption)
    | exact .uncaught (by assumption) (by assumption)
    | (apply Step.decompose; assumption)
    | skip
  case h_13 =>
    rename_i exn hs cleanup fs s
    cases hl : s.exceptions.lookup exn with
    | none => simp [hl] at h
    | some name =>
      simp only [hl, Option.bind_some] at h
      split at h <;> simp only [Option.some.injEq] at h <;> subst d
      · exact .caught hl (by assumption)
      · exact .uncaught hl (by assumption)


theorem runConfig_done {fuel : Nat} {c : Config} {v : Val} {s : State}
    (h : runConfig fuel c = .done v s) : Steps c ⟨.complete (.returned v), [], s⟩ := by
  fun_induction runConfig fuel c <;> simp_all
  · exact .refl
  · exact .cons (step_sound (by assumption)) (by assumption)
theorem runConfig_raised {fuel : Nat} {c : Config} {exn : ExceptionId} {s : State}
    (h : runConfig fuel c = .raised exn s) : Steps c ⟨.complete (.raised exn), [], s⟩ := by
  fun_induction runConfig fuel c <;> simp_all
  · exact .refl
  · exact .cons (step_sound (by assumption)) (by assumption)

def plugOrdinary : List Frame → Expr → Option Expr
  | [], e => some e
  | .ordinary k :: fs, e => plugOrdinary fs (fillItem k e)
  | _, _ => none
theorem plug_append (fs gs : List Frame) (e : Expr) :
    plugOrdinary (fs ++ gs) e = (plugOrdinary fs e).bind (plugOrdinary gs) := by
  induction fs generalizing e with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [plugOrdinary, ih]
theorem plug_contexts (ks : List CtxItem) (e : Expr) :
    plugOrdinary (ks.map Frame.ordinary).reverse e = some (fill ks e) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [List.reverse_cons, plug_append, ih, plugOrdinary, fill]
def project (c : Config) : Option (Expr × State) := do
  let e ← match c.control with
    | .eval e => some e
    | .complete (.returned v) => some (.val v)
    | .complete (.raised _) => none
  let e ← plugOrdinary c.frames e
  return (e, c.state)
theorem legacy_step_simulates (h : Cjr.Step e s e' t) :
    ∃ d, Steps (start e s) d ∧ project d = some (e',t) := by
  unfold Cjr.Step Cjr.step at h
  cases hd : decompose e with
  | mk ks r =>
    rw [hd] at h
    cases hb : baseStep r s with
    | none => simp [hb] at h
    | some pair =>
      rcases pair with ⟨r',u⟩
      simp [hb] at h
      rcases h with ⟨rfl,rfl⟩
      refine ⟨⟨.eval r', ks.reverse.map Frame.ordinary, u⟩, ?_, ?_⟩
      · cases ks with
        | nil =>
          have hf := decompose_fill e
          rw [hd] at hf
          simp only [fill] at hf
          subst e
          exact .cons (.core hb) .refl
        | cons k ks =>
          apply Steps.cons (.decompose hd)
          simpa using (Steps.cons (Step.core hb) (Steps.refl))
      · simp [project, plug_contexts]

/-- Unwinding a scoped mutable binding removes precisely its local slot. -/
theorem unwind_pop (exn : ExceptionId) (slot : StackId) (fs : List Frame) (s : State) :
    Step ⟨.complete (.raised exn), .ordinary (.popCtx slot) :: fs, s⟩
      ⟨.complete (.raised exn), fs, {s with stack := s.stack.erase slot}⟩ := .unwind

@[simp] theorem lookup_erased_self {K V : Type} [DecidableEq K] (m : FMap K V) (k : K) :
    (m.erase k).lookup k = none := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rcases p with ⟨a,v⟩
    by_cases he : a = k <;> simp_all [FMap.erase, FMap.lookup, eq_comm]

theorem unwound_slot_absent (s : State) (slot : StackId) :
    (unwindState (.popCtx slot) s).stack.lookup slot = none := lookup_erased_self s.stack slot

/-- A normally completed finally resumes the exact pending completion. -/
theorem finally_preserves_pending (v : Val) (pending : Completion) (fs : List Frame) (s : State) :
    step ⟨.complete (.returned v), .finally pending :: fs, s⟩ =
      some ⟨.complete pending, fs, s⟩ := by
  cases v <;> simp [step]

/-- An exception from finally replaces either a pending value or pending exception. -/
theorem finally_replaces_pending (exn : ExceptionId) (pending : Completion) (fs : List Frame) (s : State) :
    step ⟨.complete (.raised exn), .finally pending :: fs, s⟩ =
      some ⟨.complete (.raised exn), fs, s⟩ := rfl

theorem selected_handler_skips_siblings
    (lookup : s.exceptions.lookup exn = some name)
    (chosen : select s.exceptionTypes name exn hs = some body) :
    Step ⟨.complete (.raised exn), .handler hs cleanup :: fs, s⟩
      ⟨.eval body, .ensure cleanup :: fs, s⟩ := .caught lookup chosen

theorem run_done (h : run fuel e s = .done v t) :
    Steps (start e s) ⟨.complete (.returned v), [], t⟩ := by
  unfold run at h
  split at h
  · exact runConfig_done h
  · contradiction

theorem run_raised (h : run fuel e s = .raised exn t) :
    Steps (start e s) ⟨.complete (.raised exn), [], t⟩ := by
  unfold run at h
  split at h
  · exact runConfig_raised h
  · contradiction

/-- The executable machine has a unique next configuration. -/
theorem step_functional (a : step c = some d) (b : step c = some e) : d = e :=
  Option.some.inj (a.symm.trans b)

end Cjr.Exceptions

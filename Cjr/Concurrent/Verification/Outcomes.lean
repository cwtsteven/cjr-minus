import Cjr.Concurrent.Examples.RaceFreedom
import Cjr.Concurrent.Verification.Schedules

namespace Cjr.Concurrent.Verification

/-- Observable language outcomes. Timeouts and invalid scheduler choices are runner outcomes. -/
inductive Outcome where
  | returned (v : Val)
  | raised (exn : ExceptionId)
  | deadlock | stuck | race | unresolved | invalidMemory | invalidDeclarations | invalidCapture
  deriving Repr

def diagnosticOutcome : Diagnostic → Outcome
  | .raceError _ => .race
  | .unresolvedOrdering _ => .unresolved
  | .invalidMemory .. => .invalidMemory

def observe : RunResult → Option Outcome
  | .done v _ => some (.returned v)
  | .raised x _ => some (.raised x)
  | .deadlock _ => some .deadlock
  | .stuck _ => some .stuck
  | .diagnostic d _ => some (diagnosticOutcome d)
  | .invalidCapture _ => some .invalidCapture
  | .invalidDeclarations => some .invalidDeclarations
  | .invalidSchedule .. | .timeout _ => none

def Legal (schedule : Scheduler) : Prop :=
  ∀ prev first rest, schedule prev (first :: rest) ∈ first :: rest

def LegalSeries (series : ScheduleSeries) := ∀ i, Legal (series i)

def Happens (e : Expr) (o : Outcome) : Prop :=
  ∃ schedule fuel, LegalSeries schedule ∧ observe (runWithSeries schedule fuel e Exceptions.Examples.initial) = some o

def Deterministic (e : Expr) : Prop := ∀ a b, Happens e a → Happens e b → a = b

def Allowed (P : Outcome → Prop) (bound fuel : Nat) (r : RunResult) : Prop :=
  match observe r with
  | some o => P o
  | none => match r with | .timeout _ => fuel < bound | _ => False

/-- Every legal schedule produces an allowed outcome with sufficient fuel.
The same contract classifies any earlier observable result. -/
def Outcomes (e : Expr) (P : Outcome → Prop) : Prop :=
  ∃ bound, ∀ sc, LegalSeries sc → ∀ fuel, Allowed P bound fuel (runWithSeries sc fuel e Exceptions.Examples.initial)

theorem Outcomes.elim (contract : Outcomes e P) (h : Happens e o) : P o := by
  obtain ⟨n,ok⟩ := contract
  obtain ⟨sc,f,legal,h⟩ := h
  simpa [Allowed,h] using ok sc legal f

theorem deterministic_of_single (h : Outcomes e (· = o)) : Deterministic e :=
  fun _ _ a b => (h.elim a).trans (h.elim b).symm

theorem nondeterministic_of_two (a : Happens e x) (b : Happens e y) (diff : x ≠ y) :
    ¬ Deterministic e := fun d => diff (d _ _ a b)

private theorem allowed_weaken (h : Allowed P m f r) (le : m ≤ n) : Allowed P n f r := by
  cases r <;> simp_all [Allowed,observe] <;> omega

private theorem allowed_succ (h : Allowed P n f r) : Allowed P (n+1) (f+1) r := by
  cases r <;> simp_all [Allowed,observe]

def AtWorld (P : Outcome → Prop) (bound : Nat) (w : World) (h : List Race.Event) : Prop :=
  ∀ sc, LegalSeries sc → ∀ prev fuel, Allowed P bound fuel (runSeries sc fuel prev w h)

def Compatible : Option (List Race.Event) → World → List Race.Event → Prop
  | some saved, _, h => saved = h
  | none, w, h => ∀ ⦃n tr tid err⦄, PrefixSteps w h n tr →
      checkedStep tr tid n ≠ some (.error (.raceError err)) ∧
      checkedStep tr tid n ≠ some (.error (.unresolvedOrdering err))

def Certified (P : Outcome → Prop) (bound : Nat) (w : World) (mode : Option (List Race.Event)) :=
  ∀ h, Compatible mode w h → AtWorld P bound w h

def Handles (P : Outcome → Prop) (bound : Nat) :
    Option (Except Diagnostic (World × List Race.Event)) → Prop
  | some (.ok (n,tr)) => AtWorld P bound n tr
  | some (.error d) => P (diagnosticOutcome d)
  | none => False

def Choice (P : Outcome → Prop) (bound : Nat) (w : World) (mode : Option (List Race.Event)) (k : ThreadId) :=
  ∀ h, Compatible mode w h → Handles P bound (checkedStep h k w)

def Choices (P : Outcome → Prop) (bound : Nat) (w : World) (mode : Option (List Race.Event)) :
    List ThreadId → Prop
  | [] => True
  | k :: ks => Choice P bound w mode k ∧ Choices P bound w mode ks

private theorem chosen (checks : Choices P bound w mode ks) (hk : k ∈ ks) : Choice P bound w mode k := by
  induction ks with
  | nil => cases hk
  | cons a ks ih =>
    rcases List.mem_cons.mp hk with rfl | mem
    · exact checks.1
    · exact ih checks.2 mem

theorem finished (P) (w : World) (mode) (c : Exceptions.Completion)
    (endMain : mainResult w = some c)
    (ok : P (match c with | .returned v => .returned v | .raised x => .raised x)) :
    Certified P 0 w mode := by
  intro h _ sc _ prev f
  cases c <;> cases f <;> simpa [runSeries,endMain,Allowed,observe] using ok

theorem endBlocked (P) (w : World) (mode) (active : mainResult w = none)
    (empty : enabled w = []) (blocked : blockedOnly w = true) (ok : P .deadlock) :
    Certified P 1 w mode := by
  intro h _ sc _ prev f
  cases f <;> simp [runSeries,active,empty,blocked,Allowed,observe,ok]

theorem allChoices (P) (rank) (w : World) (mode) (first : ThreadId) (rest)
    (active : mainResult w = none) (enabled' : enabled w = first :: rest)
    (checks : Choices P rank w mode (first :: rest)) : Certified P (rank+1) w mode := by
  intro h compatible sc legal prev f
  cases f with
  | zero => simp [runSeries,active,Allowed,observe]
  | succ f =>
    have mem := legal 0 prev first rest
    have test : (first :: rest).contains (sc 0 prev (first :: rest)) = true := by
      apply List.contains_iff_exists_mem_beq.mpr
      exact ⟨_,mem,by cases sc 0 prev (first :: rest) with | mk i => exact decide_eq_true rfl⟩
    simp only [runSeries,active,enabled',test,↓reduceIte]
    have ok := chosen checks mem h compatible
    cases result : checkedStep h (sc 0 prev (first :: rest)) w with
    | none => simp [result,Handles] at ok
    | some v =>
      cases v with
      | error d => simpa [result,Handles,Allowed,observe] using ok
      | ok p =>
        obtain ⟨n,tr⟩ := p
        have tail : AtWorld P rank n tr := by simpa [result,Handles] using ok
        have next := tail (fun i => sc (i+1)) (fun i => legal (i+1)) (sc 0 prev (first :: rest)) f
        exact allowed_succ next

private theorem weaken_at (h : AtWorld P m w tr) (le : m ≤ n) : AtWorld P n w tr :=
  fun sc legal prev f => allowed_weaken (h sc legal prev f) le

theorem rawChoice (P) (bound child) (w n : World) (k : ThreadId) (t : Thread)
    (active : mainResult w = none) (valid : invalidAccess w k = none)
    (found : w.threads.lookup k = some t) (next : step k w = some n)
    (later : Certified P child n none) (le : child ≤ bound) : Choice P bound w none k := by
  intro h compatible
  have advanceOK {tr} (ok : checkedStep h k w = some (.ok (n,tr))) : AtWorld P bound n tr := by
    apply weaken_at _ le
    apply later tr
    intro last events tid err past
    exact compatible (.cons ok past)
  generalize eq : checkedStep h k w = result
  unfold checkedStep at eq
  simp only [active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, valid,next,found,
    Bind.bind, Option.bind] at eq
  split at eq
  · subst result; apply advanceOK; simp [checkedStep, *]
  · rename_i e ev
    split at eq
    · rename_i d hd
      have bad : checkedStep h k w = some (.error d) := by simp [checkedStep,active,valid,next,found,ev,hd]
      unfold verdict at hd
      repeat' split at hd
      all_goals simp only [Option.some.injEq, reduceCtorEq] at hd
      all_goals subst d
      all_goals first | exact False.elim ((compatible .refl).1 bad) | exact False.elim ((compatible .refl).2 bad)
    · subst result; apply advanceOK; simp [checkedStep, *]

theorem checkedChoice (P) (bound child) (w n : World) (h tr) (k : ThreadId)
    (ok : checkedStep h k w = some (.ok (n,tr))) (later : Certified P child n (some tr))
    (le : child ≤ bound) : Choice P bound w (some h) k := by
  intro events same
  change h = events at same
  subst events
  rw [ok]
  exact weaken_at (later tr rfl) le

theorem errorChoice (P) (bound) (w : World) (h) (k : ThreadId) (d : Diagnostic)
    (hit : checkedStep h k w = some (.error d)) (ok : P (diagnosticOutcome d)) :
    Choice P bound w (some h) k := by
  intro events same
  change h = events at same
  subst events
  simpa [hit,Handles] using ok

theorem startContract (e : Expr) (P) (bound) (mode)
    (valid : Captures.check e = []) (compat : Compatible mode (start e Exceptions.Examples.initial) [])
    (cert : Certified P bound (start e Exceptions.Examples.initial) mode) : Outcomes e P := by
  refine ⟨bound,?_⟩
  intro sc legal fuel
  simpa [runWithSeries,valid,show Exceptions.validDeclarations Exceptions.Examples.initial.exceptionTypes = true by decide] using
    cert [] compat sc legal ⟨0⟩ fuel

end Cjr.Concurrent.Verification

import Cjr.Concurrent.Verification.Outcomes

namespace Cjr.Concurrent.Verification

/-- Partial correctness also covers unfair schedules that can run forever. -/
def PartialResult (P : Outcome → Prop) (r : RunResult) : Prop :=
  match r with
  | .timeout _ => True
  | other => ∃ o, observe other = some o ∧ P o

structure Position where
  prev : ThreadId
  world : World
  trace : List Race.Event

def picks (policy : Option Scheduler) (p : Position) (cs : List ThreadId) :=
  match policy with | none => cs | some sc => [sc p.prev cs]

def Every {α} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: rest => P a ∧ Every P rest

theorem Every.get {P : α → Prop} (all : Every P xs) (mem : x ∈ xs) : P x := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | hit
    · exact all.1
    · exact ih all.2 hit

def EdgeIn (graph : List Position) (p : Position) (k : ThreadId) : Prop :=
  ∃ q ∈ graph, q.prev = k ∧ checkedStep p.trace k p.world = some (.ok (q.world,q.trace))

def Row (graph : List Position) (policy : Option Scheduler) (P : Outcome → Prop) (p : Position) : Prop :=
  match mainResult p.world with
  | some (.returned v) => P (.returned v)
  | some (.raised x) => P (.raised x)
  | none => match enabled p.world with
    | [] => False
    | k :: ks => Every (EdgeIn graph p) (picks policy p (k :: ks))

def Matches (policy : Option Scheduler) (sc : Scheduler) := ∀ s ∈ policy, s = sc

def PartialOutcomes (e : Expr) (policy : Option Scheduler) (P : Outcome → Prop) : Prop :=
  ∀ sc, LegalSeries sc → (∀ i, Matches policy (sc i)) → ∀ fuel, PartialResult P (runWithSeries sc fuel e Exceptions.Examples.initial)

theorem finite_invariant (graph : List Position) (policy : Option Scheduler) (P : Outcome → Prop)
    (rows : Every (Row graph policy P) graph) (initial : p ∈ graph)
    (legal : LegalSeries sc) (sched : ∀ i, Matches policy (sc i)) (fuel : Nat) :
    PartialResult P (runSeries sc fuel p.prev p.world p.trace) := by
  induction fuel generalizing p sc with
  | zero =>
    have row := rows.get initial
    cases h : mainResult p.world with
    | none => simp [runSeries,h,PartialResult]
    | some c => cases c <;> simpa [Row,runSeries,h,PartialResult,observe] using row
  | succ f ih =>
    have row := rows.get initial
    cases h : mainResult p.world with
    | some c => cases c <;> simpa [Row,h,runSeries,PartialResult,observe] using row
    | none =>
      cases cs : enabled p.world with
      | nil => simp [Row,h,cs] at row
      | cons k ks =>
        let who := sc 0 p.prev (k :: ks)
        have mem := legal 0 p.prev k ks
        have picked : who ∈ picks policy p (k :: ks) := by
          cases policy with
          | none => exact mem
          | some s => have eq := sched 0 s rfl; simp [picks,eq,who]
        have legalTest : (k :: ks).contains who = true :=
          List.contains_iff_exists_mem_beq.mpr ⟨who,mem,by cases who with | mk i => exact decide_eq_true rfl⟩
        have options : Every (EdgeIn graph p) (picks policy p (k :: ks)) := by simpa [Row,h,cs] using row
        obtain ⟨q,inGraph,previous,edge⟩ := options.get picked
        have next := ih inGraph (sc := fun i => sc (i+1)) (fun i => legal (i+1)) (fun i => sched (i+1))
        rw [previous] at next
        simp only [runSeries,h,cs,show sc 0 p.prev (k :: ks) = who from rfl,legalTest,↓reduceIte,edge]
        exact next

theorem edgeAt (graph : List Position) (p q : Position) (k : ThreadId) (i : Nat)
    (found : graph[i]? = some q) (who : q.prev = k)
    (ok : checkedStep p.trace k p.world = some (.ok (q.world,q.trace))) : EdgeIn graph p k :=
  ⟨q,List.mem_of_getElem? found,who,ok⟩

theorem fromGraph (e : Expr) (policy : Option Scheduler) (P : Outcome → Prop) (graph : List Position)
    (rows : Every (Row graph policy P) graph)
    (atStart : graph[0]? = some ⟨⟨0⟩,start e Exceptions.Examples.initial,[]⟩)
    (valid : Captures.check e = []) : PartialOutcomes e policy P := by
  intro sc legal sched fuel
  simpa [runWithSeries,valid,show Exceptions.validDeclarations Exceptions.Examples.initial.exceptionTypes = true by decide] using
    finite_invariant graph policy P rows (List.mem_of_getElem? atStart) legal sched fuel

end Cjr.Concurrent.Verification

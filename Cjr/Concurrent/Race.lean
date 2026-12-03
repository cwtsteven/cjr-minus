import Cjr.Concurrent.Mutex

namespace Cjr.Concurrent.Race

inductive Cell where
  | raw (address : Loc)
  | object (id : ObjId) (field : Nat)
  | stack (thread : ThreadId) (slot : StackId) (field : Option Nat)
  deriving Repr, DecidableEq

def overlaps (a b : Cell) : Bool :=
  match a, b with
  | .stack t l i, .stack u k j => t == u && l == k && (i.isNone || j.isNone || i == j)
  | _, _ => decide (a = b)

inductive Kind where
  | read | write | initialize | deallocate
  deriving Repr, DecidableEq

structure Access where
  cell : Cell
  kind : Kind
  deriving Repr, DecidableEq

inductive Action where
  | freeRaw (base : Loc)
  | memory
  | spawn (child : ThreadId)
  | publish (future : FutureId)
  | observe (future : FutureId)
  | observeFailed (future : FutureId)
  | release (mutex : MutexId)
  | acquire (mutex : MutexId)
  deriving Repr, DecidableEq

structure Event where
  id : Nat
  thread : ThreadId
  action : Action
  accesses : List Access := []
  deriving Repr, DecidableEq

/-- Events are numbered in trace order. The number alone never supplies an edge. -/
def direct (includeFailed : Bool) (a b : Event) : Bool :=
  a.id < b.id && (a.thread == b.thread || match a.action, b.action with
    | .spawn child, _ => child == b.thread
    | .publish f, .observe g => f == g
    | .publish f, .observeFailed g => includeFailed && f == g
    | .release m, .acquire n => m == n
    | _, _ => false)

/-- A nonempty path through intermediate events in the given prefix (newest first). -/
inductive HB (includeFailed : Bool) : List Event → Event → Event → Prop where
  | edge (h : direct includeFailed a b = true) : HB includeFailed [] a b
  | skip (h : HB includeFailed rest a b) : HB includeFailed (e :: rest) a b
  | via (prefixPath : HB includeFailed rest a e) (edge : direct includeFailed e b = true) : HB includeFailed (e :: rest) a b

/-- Backward reachability. Each trace event is visited once per query. -/
def reaches (includeFailed : Bool) (a : Event) : List Event → List Event → Bool
  | [], targets => targets.any (direct includeFailed a)
  | e :: rest, targets =>
    reaches includeFailed a rest (if targets.any (direct includeFailed e) then e :: targets else targets)

theorem reaches_correct (history : List Event) (a : Event) (targets : List Event) :
    reaches includeFailed a history targets = true ↔ ∃ b ∈ targets, HB includeFailed history a b := by
  induction history generalizing targets with
  | nil =>
    simp only [reaches, List.any_eq_true]
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨b, hb, .edge h⟩
    · rintro ⟨b, hb, h⟩
      cases h with | edge h => exact ⟨b, hb, h⟩
  | cons e rest ih =>
    simp only [reaches, ih]
    constructor
    · rintro ⟨x, hx, path⟩
      split at hx
      · rename_i connected
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨b, hb, edge⟩ := List.any_eq_true.mp connected
          exact ⟨b, hb, .via path edge⟩
        · exact ⟨x, hx, .skip path⟩
      · exact ⟨x, hx, .skip path⟩
    · rintro ⟨b, hb, path⟩
      cases path with
      | skip h => exact ⟨b, by split <;> simp_all, h⟩
      | via h edge =>
        have connected := List.any_eq_true.mpr ⟨b, hb, edge⟩
        exact ⟨e, by simp [connected], h⟩

def conflicts (a b : Access) : Bool :=
  overlaps a.cell b.cell && !(a.kind == .read && b.kind == .read)

structure Error where
  prior : Event
  attempted : Event
  first : Access
  second : Access
  deriving Repr

/-- Declarative predicate for a proposed next event on a prefix. -/
def Races (includeFailed : Bool) (history : List Event) (e : Event) : Prop :=
  ∃ p ∈ history, p.thread ≠ e.thread ∧ ¬ HB includeFailed history p e ∧
    ∃ a ∈ p.accesses, ∃ b ∈ e.accesses, conflicts a b = true

def candidates (includeFailed : Bool) (history : List Event) (e : Event) : List Error :=
  history.flatMap fun p =>
    if decide (p.thread = e.thread) || reaches includeFailed p history [e] then [] else
      p.accesses.flatMap fun a =>
        (e.accesses.filter (conflicts a)).map fun b => ⟨p, e, a, b⟩

def detect (includeFailed : Bool) (history : List Event) (e : Event) : Option Error :=
  (candidates includeFailed history e).head?

theorem detect_correct (history : List Event) (e : Event) :
    (detect includeFailed history e).isSome = true ↔ Races includeFailed history e := by
  have nonempty (xs : List Error) : xs.head?.isSome = true ↔ ∃ x, x ∈ xs := by
    cases xs <;> simp
  rw [detect, nonempty]
  unfold Races candidates
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨x, p, hp, hx⟩
    split at hx
    · simp at hx
    · rename_i noEdge
      have h : p.thread ≠ e.thread ∧ ¬ HB includeFailed history p e := by
        simpa [reaches_correct] using noEdge
      obtain ⟨a, ha, mapped⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, hb, _⟩ := List.mem_map.mp mapped
      exact ⟨p, hp, h.1, h.2, a, ha, b, (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩
  · rintro ⟨p, hp, diff, unordered, a, ha, b, hb, conflict⟩
    refine ⟨⟨p,e,a,b⟩, p, hp, ?_⟩
    simp [diff, reaches_correct, unordered, List.mem_flatMap, List.mem_map,
      List.mem_filter, ha, hb, conflict]

/-- Adding possible failed-get edges preserves every existing path. -/
theorem HB.include_failed (h : HB false history a b) : HB true history a b := by
  have extend {u v : Event} (edge : direct false u v = true) : direct true u v = true := by
    cases hu : u.action <;> cases hv : v.action <;> simp_all [direct]
  induction h with
  | edge h => exact .edge (extend h)
  | skip _ ih => exact .skip ih
  | via _ edge ih => exact .via ih (extend edge)

theorem definite_implies_possible (h : Races true history e) : Races false history e := by
  obtain ⟨p, hp, diff, unordered, pair⟩ := h
  exact ⟨p, hp, diff, (fun path => unordered path.include_failed), pair⟩

theorem detect_witness (h : detect policy history e = some err) :
    err.prior ∈ history ∧ err.attempted = e ∧ err.prior.thread ≠ e.thread ∧
    ¬ HB policy history err.prior e ∧ err.first ∈ err.prior.accesses ∧
    err.second ∈ e.accesses ∧ conflicts err.first err.second = true := by
  have member := List.mem_of_mem_head? (Option.mem_def.mpr h)
  obtain ⟨p, hp, choices⟩ := List.mem_flatMap.mp (show err ∈ candidates policy history e from member)
  split at choices
  · simp at choices
  · rename_i noEdge
    have diff : p.thread ≠ e.thread ∧ ¬ HB policy history p e := by
      simpa [reaches_correct] using noEdge
    obtain ⟨a, ha, mapped⟩ := List.mem_flatMap.mp choices
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mapped
    subst err
    exact ⟨hp, rfl, diff.1, diff.2, ha, (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩

end Cjr.Concurrent.Race

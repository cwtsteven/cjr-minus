import Caption

/-! Compositional memory-effect contract. The trace is newest first, as in
Concurrent.Race. The allocation frontier never goes backwards, even on free.
Client actions are unrestricted in the transition relation: their interference
obligations are hypotheses of the theorem, not a filter on executable steps. -/
namespace Cjr.Webview.Separation
open Concurrent

structure Block where
  base : Loc
  owner : ThreadId
  caption : String
  deriving DecidableEq, Repr

def Block.contains (b : Block) (q : Loc) := b.base ≤ q ∧ q < b.base + capacity b.caption

/-- A thread can suspend at any point in a caption, including between two reads. -/
structure Cursor where
  block : Block
  pending : List ByteOp

structure State where
  next : Int := 0
  issued : List Block := []
  active : ThreadId → Option Cursor := fun _ => none
  history : List Race.Event := []
  -- Caller-supplied memory actions, including reads for borrowed buffers.
  externalEvents : List Race.Event := []

def event (s : State) (t : ThreadId) (act : Race.Action) (xs : List Race.Access) : Race.Event :=
  ⟨s.history.length,t,act,xs⟩

def startCaption (s : State) (tid : ThreadId) (caption : String) : State :=
  let b : Block := ⟨s.next,tid,caption⟩
  let c : Cursor := ⟨b,(byteOps caption).drop 1⟩
  {s with
    next := s.next + capacity caption
    issued := b :: s.issued
    active := fun t => if t = tid then some c else s.active t
    history := event s tid .memory (ByteOp.init.footprint b.base (capacity caption)) :: s.history}

def advanceCaption (s : State) (tid : ThreadId) (c : Cursor) (op : ByteOp) (rest : List ByteOp) : State :=
  let action := if op = .free then Race.Action.freeRaw c.block.base else .memory
  {s with
    active := fun t => if t = tid then
      (if rest.isEmpty then none else some {c with pending := rest}) else s.active t
    history := event s tid action (op.footprint c.block.base (capacity c.block.caption)) :: s.history}

def clientStep (s : State) (tid : ThreadId) (act : Race.Action) (xs : List Race.Access)
    (reserved : Nat) : State :=
  let e := event s tid act xs
  {s with next := s.next + reserved, history := e :: s.history, externalEvents := e :: s.externalEvents}

inductive Step : State → State → Prop where
  | beginText (idle : s.active tid = none) : Step s (startCaption s tid caption)
  | byte (active : s.active tid = some c) (work : c.pending = op :: rest) :
      Step s (advanceCaption s tid c op rest)
  | caller : Step s (clientStep s tid act xs reserved)

inductive Reach : State → Prop where
  | initial : Reach {}
  | step : Reach s → Step s u → Reach u

def PrivateAt (bs : List Block) (tid : ThreadId) (a : Race.Access) :=
  ∃ b ∈ bs, b.owner = tid ∧ ∃ p, a.cell = .raw p ∧ b.contains p

structure Invariant (s : State) : Prop where
  below : ∀ b ∈ s.issued, b.base + capacity b.caption ≤ s.next
  disjoint : ∀ b ∈ s.issued, ∀ c ∈ s.issued, b ≠ c → ∀ p, b.contains p → ¬c.contains p
  cursor : ∀ t c, s.active t = some c → c.block ∈ s.issued ∧ c.block.owner = t ∧
    ∀ op ∈ c.pending, op ∈ byteOps c.block.caption
  provenance : ∀ e ∈ s.history, e ∈ s.externalEvents ∨ ∀ a ∈ e.accesses, PrivateAt s.issued e.thread a

private theorem footprint (b : Block) (h : b ∈ bs) (op : ByteOp) (hop : op ∈ byteOps b.caption)
    (ha : a ∈ op.footprint b.base (capacity b.caption)) : PrivateAt bs b.owner a := by
  obtain ⟨q,hq,hlo,hhi⟩ := byteOp_within hop ha
  exact ⟨b,h,rfl,q,hq,hlo,hhi⟩

theorem invariant {s : State} (r : Reach s) : Invariant s := by
  induction r with
  | initial => constructor <;> simp
  | @step s u _ step ih =>
    cases step with
    | @beginText _ tid caption idle =>
      let b : Block := ⟨s.next,tid,caption⟩
      have pos : 0 < (capacity caption : Int) := by unfold capacity; omega
      have sep : ∀ c ∈ s.issued, ∀ p, c.contains p → ¬b.contains p := by
        intro c hc p inside outside
        have upper := ih.below c hc
        exact Int.not_lt_of_ge (Int.le_trans upper outside.1) inside.2
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | old
        · exact Int.le_refl _
        · exact Int.le_trans (ih.below _ old) (Int.le_add_of_nonneg_right (Int.le_of_lt pos))
      · intro x hx y hy ne q hq
        rcases List.mem_cons.mp hx with rfl | old <;> rcases List.mem_cons.mp hy with rfl | prior
        · exact False.elim (ne rfl)
        · exact fun h => sep _ prior _ h hq
        · exact sep _ old _ hq
        · exact ih.disjoint _ old _ prior ne _ hq
      · intro t c hc
        by_cases ht : t = tid
        · subst t; simp [startCaption] at hc; subst c
          exact ⟨.head _,rfl,fun _ hm => List.mem_of_mem_tail hm⟩
        · obtain ⟨hb,ho,hw⟩ := ih.cursor t c (by simpa [startCaption,ht] using hc)
          exact ⟨.tail _ hb,ho,hw⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · right; exact fun _ ha => footprint b (.head _) .init (by simp [byteOps]) ha
        · rcases ih.provenance e he with ext | priv
          · exact .inl ext
          · right; intro a ha; obtain ⟨x,hx,other⟩ := priv a ha; exact ⟨x,.tail _ hx,other⟩
    | @byte c op rest _ tid active work =>
      obtain ⟨hb,owner,ops⟩ := ih.cursor tid c active
      constructor
      · exact ih.below
      · exact ih.disjoint
      · intro t x hx
        by_cases ht : t = tid
        · subst t; cases rest with
          | nil => simp [advanceCaption] at hx
          | cons a as =>
            simp [advanceCaption] at hx; subst x
            exact ⟨hb,owner,fun o ho => ops o (work ▸ .tail _ ho)⟩
        · exact ih.cursor t x (by simpa [advanceCaption,ht] using hx)
      · intro e he; rcases List.mem_cons.mp he with rfl | he
        · right; intro a ha
          exact owner ▸ footprint c.block hb op (ops op (work ▸ .head _)) ha
        · exact ih.provenance e he
    | @caller _ tid act xs n =>
      constructor
      · exact fun b hb => Int.le_trans (ih.below b hb) (Int.le_add_of_nonneg_right (Int.natCast_nonneg n))
      · exact ih.disjoint
      · exact ih.cursor
      · intro e he; rcases List.mem_cons.mp he with rfl | he
        · exact .inl (.head _)
        · exact (ih.provenance _ he).imp (List.mem_cons_of_mem _) id

/-- Borrowed reads count as external memory effects. Clients may use locks,
spawn, or successful gets to order conflicts within their own memory. They
must respect the allocation boundary of each helper's private buffer. -/
structure CallerContract (s : State) : Prop where
  separates : ∀ e ∈ s.externalEvents, ∀ a ∈ e.accesses, ∀ b ∈ s.issued,
    ∀ q, a.cell = .raw q → ¬b.contains q
  orders : ∀ p ∈ s.externalEvents, ∀ e ∈ s.externalEvents, p.id < e.id → p.thread ≠ e.thread →
    ∀ a ∈ p.accesses, ∀ b ∈ e.accesses, Race.conflicts a b = true → Race.HB false s.history p e

private theorem raw_eq {a b : Race.Access} (ha : a.cell = .raw q)
    (h : Race.conflicts a b = true) : b.cell = .raw q := by
  cases hc : b.cell <;> simp_all [Race.conflicts,Race.overlaps]

private theorem raw_eq_right {a b : Race.Access} (hb : b.cell = .raw q)
    (h : Race.conflicts a b = true) : a.cell = .raw q := by
  cases hc : a.cell <;> simp_all [Race.conflicts,Race.overlaps]

theorem api_orders_conflicts (r : Reach s) (caller : CallerContract s)
    (hp : p ∈ s.history) (he : e ∈ s.history) (before : p.id < e.id) (different : p.thread ≠ e.thread)
    (ha : a ∈ p.accesses) (hb : b ∈ e.accesses) (conflict : Race.conflicts a b = true) :
    Race.HB false s.history p e := by
  have inv := invariant r
  rcases inv.provenance p hp with px | pp <;> rcases inv.provenance e he with ex | ep
  · exact caller.orders p px e ex before different a ha b hb conflict
  · obtain ⟨block,mem,_,q,eq,inside⟩ := ep b hb
    exact False.elim (caller.separates _ px _ ha _ mem q (raw_eq_right eq conflict) inside)
  · obtain ⟨block,mem,_,q,eq,inside⟩ := pp a ha
    exact False.elim (caller.separates _ ex _ hb _ mem q (raw_eq eq conflict) inside)
  · obtain ⟨x,hx,ox,q,aq,iq⟩ := pp a ha
    obtain ⟨y,hy,oy,q',bq,iq'⟩ := ep b hb
    have eq := (raw_eq aq conflict).symm.trans bq
    cases eq
    by_cases same : x = y
    · subst y; exact False.elim (different (ox.symm.trans oy))
    · exact False.elim (inv.disjoint _ hx _ hy same _ iq iq')

theorem numbered (r : Reach s) : ∀ e ∈ s.history, e.id < s.history.length := by
  induction r with
  | initial => simp
  | step _ one ih =>
    cases one <;> intro e he <;>
      rcases List.mem_cons.mp he with rfl | old <;>
      first | exact Nat.lt_succ_self _ | exact Nat.lt_trans (ih _ old) (Nat.lt_succ_self _)

theorem verdict_none (r : Reach s) (caller : CallerContract s)
    (latest : s.history = e :: past) : verdict past e = none := by
  have index : ∀ p ∈ past, p.id < e.id := by
    cases r with
    | initial => cases latest
    | step prev one =>
      cases one <;> cases latest <;> exact numbered prev
  have safe : ¬ Race.Races false past e := by
    rintro ⟨p,hp,ne,unordered,a,ha,b,hb,conflict⟩
    have path := api_orders_conflicts r caller (latest ▸ .tail _ hp)
      (latest ▸ .head _) (index _ hp) ne ha hb conflict
    rw [latest] at path
    cases path with
    | skip path => exact unordered path
    | via _ edge => simp [Race.direct] at edge
  cases h : Race.detect false past e with
  | none => simp [verdict,h]
  | some err => exact False.elim (safe ((Race.detect_correct _ _).mp (by simp [h])))

end Cjr.Webview.Separation

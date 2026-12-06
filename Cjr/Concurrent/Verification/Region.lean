import Cjr.Concurrent.Verification.Projection

namespace Cjr.Concurrent.Verification

local instance : LawfulBEq ThreadId where
  eq_of_beq := by rintro ⟨a⟩ ⟨b⟩ h; exact congrArg ThreadId.mk (of_decide_eq_true h)
  rfl := by rintro ⟨a⟩; exact decide_eq_true rfl


/-- Discharge disjoint accesses before asking for a happens-before path. -/
def orderedAccesses (history : List Race.Event) (e : Race.Event) : Bool :=
  history.all fun p =>
    decide (p.thread = e.thread) ||
    !(p.accesses.any fun a => e.accesses.any (Race.conflicts a)) ||
    Race.reaches false p history [e]

theorem clear_of_ordered (ok : orderedAccesses history e = true) : verdict history e = none := by
  have clear : ¬ Race.Races false history e := by
    rintro ⟨p,hp,diff,unordered,a,ha,b,hb,conflict⟩
    have pair : (p.accesses.any fun x => e.accesses.any (Race.conflicts x)) = true :=
      List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b,hb,conflict⟩⟩
    have chk := List.all_eq_true.mp ok p hp
    have reach : Race.reaches false p history [e] = true := by simpa [diff,pair] using chk
    exact unordered (by simpa using (Race.reaches_correct history p [e]).mp reach)
  cases hd : Race.detect false history e with
  | none => simp [verdict,hd]
  | some x =>
    exact False.elim (clear ((Race.detect_correct history e).mp (by simp [hd])))

theorem clear_empty (h : List Race.Event) (e : Race.Event) (empty : e.accesses = []) :
    verdict h e = none := by
  apply clear_of_ordered
  simp [orderedAccesses, empty]

abbrev Labels := List (ThreadId × Nat)
abbrev Pool := Nat → Thread

structure Region where
  base : World
  history : List Race.Event
  allowed : Labels

def Records (pool : Pool) (ls : Labels) (k : ThreadId) (t : Thread) : Prop :=
  ∃ i, (k,i) ∈ ls ∧ pool i = t

def Covers (pool : Pool) (r : Region) (w : World) : Prop :=
  shared w = r.base ∧ ∀ k t, w.threads.lookup k = some t → Records pool r.allowed k t

def Region.Safe (pool : Pool) (r : Region) : Prop :=
  ∀ w, Covers pool r w → SafeFrom w r.history

def decode (pool : Pool) (ls : Labels) : FMap ThreadId Thread :=
  ls.map fun (k,i) => (k, pool i)

/-- A certificate names each replacement thread and checks that every other
possible local control is still admitted in the destination region. -/
structure Move (pool : Pool) (src : Region) (patch : World) (tr : List Race.Event)
    (dst : Region) (writes : Labels) : Prop where
  base : shared patch = dst.base
  history : tr = dst.history
  replaced : patch.threads = decode pool writes
  writesAllowed : writes.all (fun x => decide (x ∈ dst.allowed)) = true
  preserved : src.allowed.all (fun x => decide (x.1 ∈ writes.map Prod.fst) || decide (x ∈ dst.allowed)) = true

def rebuild (base : World) (pool : Pool) (ws : Labels) : World :=
  {base with threads := decode pool ws}

theorem Move.within (pool : Pool) (r : Region) (ws : Labels)
    (clean : shared r.base = r.base)
    (ok : ws.all (fun x => decide (x ∈ r.allowed)) = true) :
    Move pool r (rebuild r.base pool ws) r.history r ws :=
  ⟨clean, rfl, rfl, ok, List.all_eq_true.mpr (by intro a ha; simp [ha])⟩

private theorem lookup_mem {ls : FMap ThreadId Thread} (h : ls.lookup k = some t) : (k,t) ∈ ls := by
  induction ls with
  | nil => cases h
  | cons p ls ih =>
    obtain ⟨a,v⟩ := p
    simp only [FMap.lookup] at h
    split at h <;> simp_all [Prod.mk.injEq]

private theorem lookup_none {ls : FMap ThreadId Thread} (h : ls.lookup k = none) :
    k ∉ ls.map Prod.fst := by
  induction ls with
  | nil => simp
  | cons p ls ih =>
    simp only [FMap.lookup] at h
    split at h <;> simp_all only [reduceCtorEq, List.map_cons, List.mem_cons, not_or] <;> trivial

theorem Move.covers (m : Move pool src patch tr dst writes) (c : Covers pool src w)
    (u : Updates w n patch) : Covers pool dst n := by
  refine ⟨u.1.trans m.base, ?_⟩
  intro k t ht
  rw [u.2] at ht
  cases h : patch.threads.lookup k with
  | some a =>
    have eq : a = t := by simpa [h, Option.or] using ht
    subst a
    have mem := lookup_mem h
    rw [m.replaced] at mem
    obtain ⟨⟨_,i⟩, hi, eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨i, of_decide_eq_true (List.all_eq_true.mp m.writesAllowed _ hi), rfl⟩
  | none =>
    obtain ⟨i,hi,eq⟩ := c.2 k t (by simpa [h, Option.or] using ht)
    have absent := lookup_none h
    rw [m.replaced] at absent
    have hk : k ∉ writes.map Prod.fst := by simpa [decode, List.map_map, Function.comp_def] using absent
    have ha := List.all_eq_true.mp m.preserved _ hi
    exact ⟨i, by simpa [hk] using ha, eq⟩

inductive Continue (pool : Pool) (src : Region) (patch : World) (tr : List Race.Event) : Prop where
  | stay {ws} (move : Move pool src patch tr src ws)
  | leave {dst ws} (safe : dst.Safe pool) (move : Move pool src patch tr dst ws)

def LocalChecks (pool : Pool) (src : Region) : Labels → Prop
  | [] => True
  | (k,i) :: rest =>
    CheckAt src.base src.history k (pool i) (Continue pool src) ∧ LocalChecks pool src rest

theorem region_safe (pool : Pool) (src : Region) (checks : LocalChecks pool src src.allowed) :
    src.Safe pool := by
  have lookupCheck {ls} {k i} (hc : LocalChecks pool src ls) (hm : (k,i) ∈ ls) :
      CheckAt src.base src.history k (pool i) (Continue pool src) := by
    induction ls with
    | nil => cases hm
    | cons p ls ih =>
      obtain ⟨a,j⟩ := p
      rcases List.mem_cons.mp hm with eq | hm
      · cases eq; exact hc.1
      · exact ih hc.2 hm
  let inv (w : World) (h : List Race.Event) := (h = src.history ∧ Covers pool src w) ∨ SafeFrom w h
  have closure {w} (cov : Covers pool src w) (k : ThreadId) :
      Accepts inv (checkedStep src.history k w) := by
    cases found : w.threads.lookup k with
    | none =>
      simp [checkedStep, step, invalidAccess, found, Accepts]
    | some t =>
      obtain ⟨i, hi, rfl⟩ := cov.2 k t found
      have ok := lookupCheck checks hi
      apply lift_check found
      rw [cov.1]
      refine ⟨ok.1, ?_⟩
      have post (p tr) (c : Continue pool src p tr) (n) (u : Updates w n p) : inv n tr := by
        cases c with
        | stay m => exact Or.inl ⟨m.history, m.covers cov u⟩
        | leave safe m => exact Or.inr (m.history ▸ safe n (m.covers cov u))
      have inner := ok.2
      dsimp only at inner ⊢
      split at inner
      · trivial
      · split at inner
        · exact post _ _ inner
        · exact ⟨inner.1, post _ _ inner.2⟩
  intro w cov last trace tid err pre
  generalize he : src.history = initial at pre
  induction pre with
  | refl =>
    rw [← he]
    intro bad
    have c := closure cov tid
    simp [bad, Accepts] at c
  | cons good rest ih =>
    rw [← he] at good
    have c := (fun {k n tr} (g : checkedStep src.history k _ = some (.ok (n,tr))) =>
      show inv n tr from (by have hc := closure cov k; rw [g] at hc; exact hc)) good
    rcases c with ⟨eq, covered⟩ | safe
    · exact ih covered eq.symm
    · exact safe rest


theorem certifyStart (pool : Pool) (r : Region) (e : Expr) (s : State)
    (safe : r.Safe pool) (base : shared (start e s) = r.base) (hist : r.history = [])
    (control : pool 0 = {control := .eval e, stack := s.stack})
    (label : decide ((⟨0⟩,0) ∈ r.allowed) = true) : SafeFrom (start e s) [] := by
  rw [← hist]
  apply safe
  refine ⟨base, ?_⟩
  intro k t found
  simp only [start, FMap.lookup] at found
  split at found
  · rename_i key
    subst k
    cases found
    exact ⟨0, of_decide_eq_true label, control⟩
  · contradiction

end Cjr.Concurrent.Verification

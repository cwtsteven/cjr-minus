import Host
import Cjr.LinkedList.Heap

namespace Cjr.Webview
open Concurrent
set_option smartUnfolding false

/-- The source-level memory operations of a literal caption, in program order. -/
inductive ByteOp where
  | init | write (i : Nat) (v : UInt8) | read (i : Nat) | free
  deriving Repr, DecidableEq

def byteCount (s : String) := s.toUTF8.data.size
def capacity (s : String) : Nat := max (byteCount s) 1

def ByteOp.footprint (base : Loc) (size : Nat) : ByteOp → List Race.Access
  | .init => Race.rawCells base size .initialize
  | .write i _ => [⟨.raw (base + i), .write⟩]
  | .read i => [⟨.raw (base + i), .read⟩]
  | .free => Race.rawCells base size .deallocate

def byteOps (s : String) : List ByteOp :=
  [.init] ++ (s.toUTF8.data.toList.zipIdx.map fun (b,i) => .write i b) ++
    ((List.range (byteCount s)).map .read) ++ [.free]

def byteWrite (p : Expr) (byte : UInt8) (i : Nat) : Expr :=
  .store (.offset p (.val (.lit (.int i)))) (.val (.lit (.int byte.toNat)))

/-- Source identity: the writes occur under the allocator's binder and every
exit from the copy runs free on that same binding. -/
theorem text_expansion (s : String) :
    text s = .letE (some "captionBytes") (.alloc (.val (.lit (.int (capacity s)))))
      (.tryE ((s.toUTF8.data.toList.zipIdx.map fun (b,i) => byteWrite (.var "captionBytes") b i).foldr
        Expr.seq (fromUtf8 (.var "captionBytes") (.val (.lit (.int (byteCount s))))))
        [] (some (.free (.var "captionBytes")))) := by
  simp [text, capacity, byteCount, byteWrite]
  omega

theorem rawCells_within {a : Race.Access} (h : a ∈ Race.rawCells p n k) :
    ∃ i : Nat, i < n ∧ a = ⟨.raw (p+i), k⟩ := by
  simpa [Race.rawCells, List.mem_map, eq_comm] using h

theorem byteOp_within {s : String} {p : Loc} {op : ByteOp}
    (h : op ∈ byteOps s) (ha : a ∈ op.footprint p (capacity s)) :
    ∃ q, a.cell = .raw q ∧ p ≤ q ∧ q < p + capacity s := by
  have hn : byteCount s ≤ capacity s := Nat.le_max_left ..
  cases op with
  | init | free =>
    obtain ⟨i,hi,rfl⟩ := rawCells_within ha
    exact ⟨p + (i : Int),rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _), Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _⟩
  | read i =>
    simp [byteOps] at h
    simp [ByteOp.footprint] at ha; subst a
    exact ⟨p + (i : Int),rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _), Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _⟩
  | write i b =>
    have hi : i < byteCount s := by
      simp [byteOps, List.mem_map] at h
      obtain ⟨_,_,hm,rfl,rfl⟩ := h
      have := List.mem_zipIdx_iff_getElem?.mp hm
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp this
      simpa [byteCount] using bound
    simp [ByteOp.footprint] at ha; subst a
    exact ⟨p + (i : Int),rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _), Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _⟩

theorem allocation (s : String) (heap : State) :
    baseStep (.alloc (.val (.lit (.int (capacity s))))) heap =
      some (.val (.lit (.ptr heap.next)),
        {heap with raw := (initCells heap.next (capacity s)).union heap.raw,
                   blocks := heap.blocks.insert ⟨heap.next⟩ (capacity s),
                   next := heap.next + capacity s}) := by
  have h : 0 < (capacity s : Int) := by unfold capacity; omega
  change (if (capacity s : Int) > 0 then _ else _) = _
  simp; omega

theorem byte_write (p : Loc) (i : Nat) (b : UInt8) (heap : State)
    (live : heap.raw.lookup ⟨p+i⟩ = some v) :
    baseStep (.store (.val (.lit (.ptr (p+i)))) (.val (.lit (.int b.toNat)))) heap =
      some (unitExpr, {heap with raw := heap.raw.insert ⟨p+i⟩ (.lit (.int b.toNat))}) := by
  change (do let _ ← heap.raw.lookup ⟨p+i⟩; pure _) = _
  simp [live]

theorem byte_read (p : Loc) (i : Nat) (heap : State)
    (live : heap.raw.lookup ⟨p+i⟩ = some v) :
    baseStep (.load (.val (.lit (.ptr (p+i))))) heap = some (.val v, heap) := by
  change (do let u ← heap.raw.lookup ⟨p+i⟩; pure (Expr.val u, heap)) = _
  simp [live]

theorem cleanup (p : Loc) (heap : State) (block : heap.blocks.lookup ⟨p⟩ = some n) :
    baseStep (.free (.val (.lit (.ptr p)))) heap =
      some (unitExpr, {heap with raw := freeCells p n heap.raw, blocks := heap.blocks.erase ⟨p⟩}) := by
  change (do let len ← heap.blocks.lookup ⟨p⟩; pure (unitExpr, {heap with raw := freeCells p len heap.raw, blocks := heap.blocks.erase ⟨p⟩})) = _
  simp [block]

end Cjr.Webview

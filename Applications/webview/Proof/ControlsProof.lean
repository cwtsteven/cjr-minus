import OwnershipTrace

/-! Construction of certificates for text of arbitrary UTF-8 length and for the actual controls expression. -/
namespace Cjr.Webview.Direct
open Concurrent Exceptions

def writes (xs : List (UInt8 × Nat)) (p tail : Expr) : Expr :=
  (xs.map (fun (b,i) => byteWrite p b i)).foldr Expr.seq tail

theorem subst_writes (x r xs p tail) :
    substitute x r (writes xs p tail) = writes xs (substitute x r p) (substitute x r tail) := by
  induction xs with
  | nil => rfl
  | cons pr ps ih => rcases pr with ⟨b,i⟩; simp [writes,substitute,byteWrite,substituteVal] at ih ⊢; exact ih

def captionBody (s : String) (p : Expr) := Expr.tryE
  (writes s.toUTF8.data.toList.zipIdx p (fromUtf8 p (.val (.lit (.int (byteCount s))))))
  [] (some (.free p))

theorem literal (s : String) : text s = .letE (some "captionBytes")
    (.alloc (.val (.lit (.int (capacity s))))) (captionBody s (.var "captionBytes")) :=
  text_expansion s

theorem subst_body (x : String) (r : Replacement) (ok : x ≠ "uiUtf8") :
    substitute x r (captionBody s p) = captionBody s (substitute x r p) := by
  rw [captionBody,substitute,subst_writes]
  congr 2
  change Expr.app (if x == "uiUtf8" then replacementExpr r else .var "uiUtf8")
    (.struct [] [substitute x r p,.val (.lit (.int (byteCount s)))]) = _
  simp [ok]; rfl

theorem subst_literal {r : Replacement} (x : String) (ok : x ≠ "uiUtf8") (s : String) :
    substitute x r (text s) = text s := by
  rw [literal,substitute]
  by_cases eq : x = "captionBytes"
  · subst x; rfl
  · simp [binds,eq,subst_body _ _ ok,substitute,substituteVal]

private theorem writes_typed (mem : (⟨tid,p,n⟩ : Region) ∈ rs)
    (bound : ∀ pr ∈ xs, pr.2 < n) (next : Typed rs tid tail .data) :
    Typed rs tid (writes xs (.val (.lit (.ptr p))) tail) .data := by
  induction xs with
  | nil => exact next
  | cons pr ps ih =>
    rcases pr with ⟨byte,i⟩
    exact .seq (.store (.offset (.val ⟨p,rfl,mem⟩) i (bound _ (.head _))) (.val trivial))
      (ih (fun pr m => bound pr (.tail _ m)))

theorem text_typed (s : String) : Typed rs tid (text s) .data := by
  rw [literal]
  refine .letE (.alloc _ (by unfold capacity; omega)) ?_
  intro ss _ v hv
  obtain ⟨p,rfl,mem⟩ := hv
  change Typed _ _ (substitute "captionBytes" (.immutable (.lit (.ptr p))) _) _
  rw [subst_body _ _ (by decide)]
  apply Typed.protect
  · apply writes_typed mem
    · intro pr hm
      obtain ⟨i,hi⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      exact Nat.lt_of_lt_of_le (by simpa [byteCount] using i) (Nat.le_max_left ..)
    · apply Typed.call (copy := true) (f := Typed.name (name := "uiUtf8"))
      refine .copyTuple (vs' := [.lit (.ptr p),.lit (.int (byteCount s))]) rfl ?_
      refine ⟨p,byteCount s,rfl,?_⟩
      intro i hi
      have bound : i < capacity s := Nat.lt_of_lt_of_le (by simpa using hi) (Nat.le_max_left ..)
      exact ⟨_,mem,rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _),Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _⟩
  · exact .free (.val ⟨_,rfl,mem⟩)

private theorem tuple_nil : Typed rs t (.struct vs []) .data := .tuple (by simp)
private theorem tuple_cons (h : Typed rs t e .data) (rest : Typed rs t (.struct vs es) .data) :
    Typed rs t (.struct vs (e::es)) .data := by
  cases rest with
  | tuple items => exact .tuple (fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ h) (items x))
private theorem view_call (other : (name == "uiUtf8") = false) (args : Typed rs t es .data) :
    Typed rs t (.app (.var name) es) .data := by
  have fn := @Typed.name rs t name
  rw [other] at fn
  exact .call fn args

set_option maxHeartbeats 1000000 in
theorem fixture_typed : Typed rs tid Controls.program.main .data := by
  simp [Controls.program,Controls.makeProgram,Id.run,
    openView,closeView,label,button,slider,setText,setEnabled,setValue,nextEvent,
    eventKind,eventId,closed]
  repeat' first
    | exact text_typed _
    | exact Typed.val trivial
    | apply Typed.letE (k := .data)
    | apply Typed.varBind
    | apply Typed.spawn
    | (intro x)
    | apply Typed.protect
    | apply Typed.seq
    | apply Typed.branch
    | apply Typed.loop
    | apply Typed.bin
    | apply Typed.proj
    | apply Typed.stackLoad
    | apply Typed.stackAssign
    | apply Typed.get
    | apply view_call
    | rfl
    | exact tuple_nil
    | apply tuple_cons
    | simp [substBinder,subst,substVar,substitute,substituteExprs,substituteVals,
        substituteCatches,substituteCleanup,replacementExpr,binds,subst_literal]

/-- Race freedom of the existing fixture on the expanded, unmonitored host
machine, for every finite schedule and event sequence. -/
theorem controls_raceFree (run : Host.Prefix ⟨Host.initial Controls.program.main,[],[]⟩ m)
    (last : m.history = e :: past) : verdict past e = none :=
  direct_raceFree fixture_typed run last

theorem text_raceFree (s : String) (run : Host.Prefix ⟨Host.initial (text s),[],[]⟩ m)
    (last : m.history = e :: past) : verdict past e = none :=
  direct_raceFree (text_typed s) run last

end Cjr.Webview.Direct

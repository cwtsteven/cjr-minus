import Host
import Cjr.LinkedList.Heap

/-! The application shell may manipulate immutable data and thread-local slots.
The only uses of raw memory in a literal caption are covered separately. -/
namespace Cjr.Webview.Shell
open Concurrent

def nameOK (x : String) : Bool := x != "uiUtf8" && x != "$webview:uiUtf8"

mutual
def expr : Expr → Bool
  | .val v => value v
  | .var x => nameOK x
  | .recE _ _ b => expr b
  | .letE _ a b | .varBind _ a b | .seq a b | .whileE a b | .binOp _ a b
  | .app a b | .stackAssign a b => expr a && expr b
  | .assign _ a | .pop _ a | .stackLoad a | .structLoad a _ | .get a | .spawn a => expr a
  | .ifE a b c => expr a && expr b && expr c
  | .struct vs es => values vs && exprs es
  | .tryE a [] (some b) => expr a && expr b
  | _ => false
def value : Val → Bool
  | .lit _ => true
  | .recE _ _ body => expr body
  | .struct vs => values vs
def values : List Val → Bool
  | [] => true
  | v :: vs => value v && values vs
def exprs : List Expr → Bool
  | [] => true
  | e :: es => expr e && exprs es
end

-- Marker bodies are never reduced as ordinary closures in a well-formed ABI
-- call; even an ill-typed application can only reach a memory-free expression.
def replacementOK : Replacement → Bool
  | .immutable v => value v
  | .mutable _ => true

theorem replacement (h : replacementOK r) : expr (replacementExpr r) := by
  cases r <;> simp_all [replacementOK,replacementExpr,expr,value]

mutual
theorem substExpr (h : expr e) (hr : replacementOK r) : expr (substitute x r e) := by
  cases e with
  | val v => exact substVal h hr
  | var y => simp only [substitute]; split <;> first | exact replacement hr | exact h
  | recE f y b => simp only [substitute,expr]; split <;> first | exact h | exact substExpr h hr
  | letE _ a b | varBind _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [substitute,expr,Bool.and_eq_true_iff]
    exact ⟨substExpr ha hr,by split <;> first | exact hb | exact substExpr hb hr⟩
  | assign y a =>
    cases r <;> simp only [substitute]
    all_goals first | split | skip
    all_goals simpa [expr,value] using (substExpr (e := a) (x := x) h hr)
  | tryE a hs c =>
    cases hs <;> cases c <;> simp [expr] at h
    simp only [substitute,substituteCatches,substituteCleanup,expr,Bool.and_eq_true_iff]
    exact ⟨substExpr h.1 hr,substExpr h.2 hr⟩
  | ifE a b c =>
    simp only [expr,Bool.and_eq_true_iff] at h
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨substExpr h.1.1 hr,substExpr h.1.2 hr⟩, substExpr h.2 hr⟩
  | struct vs es =>
    exact Bool.and_eq_true_iff.mpr ⟨substVals (Bool.and_eq_true_iff.mp h).1 hr,
      substExprs (Bool.and_eq_true_iff.mp h).2 hr⟩
  | structStore => simp [expr] at h
  | app a b | stackAssign a b | whileE a b | seq a b | binOp _ a b =>
    exact Bool.and_eq_true_iff.mpr ⟨substExpr (e:=a) (Bool.and_eq_true_iff.mp h).1 hr,
      substExpr (e:=b) (Bool.and_eq_true_iff.mp h).2 hr⟩
  | pop _ a | stackLoad a | structLoad a _ | spawn a | get a => exact substExpr (e:=a) h hr
  | _ => simp [expr] at h
termination_by sizeOf e
theorem substVal (h : value v) (hr : replacementOK r) : value (substituteVal x r v) := by
  cases v with
  | lit => rfl
  | recE => simp only [substituteVal,value]; split <;> first | exact h | exact substExpr h hr
  | struct vs => exact substVals h hr
termination_by sizeOf v
theorem substVals (h : values vs) (hr : replacementOK r) : values (substituteVals x r vs) := by
  cases vs with
  | nil => rfl
  | cons a as => exact Bool.and_eq_true_iff.mpr ⟨substVal (Bool.and_eq_true_iff.mp h).1 hr,
      substVals (Bool.and_eq_true_iff.mp h).2 hr⟩
termination_by sizeOf vs
theorem substExprs (h : exprs es) (hr : replacementOK r) : exprs (substituteExprs x r es) := by
  cases es with
  | nil => rfl
  | cons a as => exact Bool.and_eq_true_iff.mpr ⟨substExpr (Bool.and_eq_true_iff.mp h).1 hr,
      substExprs (Bool.and_eq_true_iff.mp h).2 hr⟩
termination_by sizeOf es
end

def context (k : CtxItem) := expr (fillItem k unitExpr)
theorem fill_clean (k : CtxItem) (e : Expr) :
    expr (fillItem k e) = (context k && expr e) := by
  cases k <;> simp [context,fillItem,unitExpr,expr,exprs,value,Bool.and_assoc,Bool.and_comm]

theorem split_clean (h : expr e) (parts : decompose e = (ks,r)) :
    expr r ∧ ∀ k ∈ ks, context k = true := by
  have eq := decompose_fill e
  rw [parts] at eq
  change fill ks r = e at eq
  rw [← eq] at h
  clear eq parts e
  induction ks with
  | nil => exact ⟨h,by simp⟩
  | cons k rest ih =>
    change expr (fillItem k (fill rest r)) = true at h
    rw [fill_clean,Bool.and_eq_true_iff] at h
    obtain ⟨hr,hrest⟩ := ih h.2
    exact ⟨hr,by simpa using And.intro h.1 hrest⟩

def StackOK (s : FMap StackId Val) := ∀ k v, s.lookup k = some v → value v = true
theorem StackOK.insert (good : StackOK s) (ok : value v) : StackOK (s.insert k v) := by
  intro l u h; by_cases eq : l = k
  · subst l; simp at h; simpa [← h] using ok
  · exact good _ _ (by simpa [FMap.lookup_insert_ne _ _ _ _ eq] using h)
theorem StackOK.erase (good : StackOK s) : StackOK (s.erase k) := by
  intro l u h; by_cases eq : l = k
  · subst l; simp [Exceptions.lookup_erased_self] at h
  · exact good _ _ (by simpa [FMap.lookup_erase_ne _ _ _ eq] using h)

theorem binder (he : expr e) (hv : value v) : expr (substBinder b v e) := by
  cases b with
  | none => exact he
  | some x => exact substExpr he (r := .immutable v) hv

theorem values_append (a b : List Val) : values (a ++ b) = (values a && values b) := by
  induction a with
  | nil => simp [values]
  | cons x xs ih => simp [values,ih,Bool.and_assoc]

theorem values_get {i : Nat} (hs : values vs) (found : vs[i]? = some v) : value v := by
  induction vs generalizing i with
  | nil => simp at found
  | cons x xs ih =>
    cases i with
    | zero => simp at found; subst v; exact (Bool.and_eq_true_iff.mp hs).1
    | succ i => exact ih (Bool.and_eq_true_iff.mp hs).2 (by simpa using found)

theorem bin_val (h : binOpEval op v u = some r) : value r := by
  unfold binOpEval at h
  split at h <;> (try split at h) <;> cases h <;> rfl

structure HeapFrame (s z : State) : Prop where
  raw : z.raw = s.raw
  blocks : z.blocks = s.blocks
  next : s.next ≤ z.next

private theorem sameHeap (s : State) : HeapFrame s s := ⟨rfl,rfl,Int.le_refl _⟩

-- Eliminate the non-value operands for which the CJR head rule cannot fire.
local macro "head_operand " arg:term " at " step:ident : tactic =>
  `(tactic| cases ($arg) <;> try (change none = some _ at $(⟨step.raw⟩); contradiction))

local macro "head_result " step:ident : tactic =>
  `(tactic| (change some (_,_) = some (_,_) at $(⟨step.raw⟩); injection $step with pair; cases pair))

set_option maxHeartbeats 2000000 in
theorem base_clean {e r : Expr} {s z : State} (h : baseStep e s = some (r,z)) (he : expr e) (hs : StackOK s.stack) :
    (expr r = true ∧ StackOK z.stack) ∧ HeapFrame s z := by
  cases e <;> (try simp only [expr,Bool.and_eq_true_iff,Bool.false_eq_true] at he)
  all_goals try {change none = some _ at h; contradiction}
  case recE => head_result h; exact ⟨⟨he,hs⟩,sameHeap _⟩
  case app f a =>
    head_operand f at h; rename_i v; head_operand v at h
    rename_i f x body; head_operand a at h; head_result h
    exact ⟨⟨binder (binder he.1 he.1) he.2,hs⟩,sameHeap _⟩
  case letE x a b =>
    head_operand a at h; head_result h; exact ⟨⟨binder he.2 he.1,hs⟩,sameHeap _⟩
  case varBind x a b =>
    head_operand a at h; head_result h; exact ⟨⟨substExpr he.2 (r := .mutable _) rfl, hs.insert he.1⟩,⟨rfl,rfl,Int.le_add_of_nonneg_right (by decide)⟩⟩
  case pop l a =>
    head_operand a at h; head_result h; exact ⟨⟨he,hs.erase⟩,⟨rfl,rfl,Int.le_refl _⟩⟩
  case stackLoad a =>
    head_operand a at h; rename_i v; head_operand v at h; rename_i l; head_operand l at h; rename_i k
    change (s.stack.lookup ⟨k⟩ >>= fun v => some (Expr.val v,s)) = _ at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨⟨hs _ _ hv,hs⟩,sameHeap _⟩
  case stackAssign a b =>
    head_operand a at h; rename_i v; head_operand v at h; rename_i l; head_operand l at h; rename_i k
    head_operand b at h; rename_i v
    change (s.stack.lookup ⟨k⟩ >>= fun _ => some (unitExpr,{s with stack := s.stack.insert ⟨k⟩ v})) = _ at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨⟨rfl,hs.insert he.2⟩,⟨rfl,rfl,Int.le_refl _⟩⟩
  case ifE c a b =>
    head_operand c at h; rename_i v; head_operand v at h; rename_i l; head_operand l at h; rename_i flag
    cases flag <;> head_result h <;> first | exact ⟨⟨he.1.2,hs⟩,sameHeap _⟩ | exact ⟨⟨he.2,hs⟩,sameHeap _⟩
  case whileE a b =>
    head_result h; exact ⟨by simp [expr,unitExpr,value,he,hs],sameHeap _⟩
  case seq a b => head_operand a at h; head_result h; exact ⟨⟨he.2,hs⟩,sameHeap _⟩
  case binOp op a b =>
    head_operand a at h; rename_i v; head_operand b at h; rename_i u
    change (binOpEval op v u >>= fun v => some (Expr.val v,s)) = _ at h
    obtain ⟨_,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨⟨bin_val hv,hs⟩,sameHeap _⟩
  case struct vs es =>
    cases es with
    | nil => head_result h; exact ⟨⟨he.1,hs⟩,sameHeap _⟩
    | cons a as => head_operand a at h; head_result h
                   exact ⟨by simp_all [expr,exprs,values,values_append],sameHeap _⟩
  case structLoad a i =>
    head_operand a at h; rename_i v; head_operand v at h; rename_i vs
    change (vs[i]? >>= fun v => some (Expr.val v,s)) = _ at h
    obtain ⟨_,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨⟨values_get he hv,hs⟩,sameHeap _⟩

end Cjr.Webview.Shell

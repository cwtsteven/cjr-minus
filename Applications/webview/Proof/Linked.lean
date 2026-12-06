import Separation
import HostPrefix
import Controls

namespace Cjr.Webview.Linked
open Concurrent

/- Resolve literal sites throughout the source, including function bodies and
exception handlers. Compiler-generated literal names are reserved binders. -/
mutual
 def expand (lits : List (String × String)) : Expr → Expr
  | .val v => .val (expandVal lits v)
  | .var y => match lits.lookup y with | some s => text s | none => .var y
  | .recE f y e => .recE f y (expand lits e)
  | .app a b => .app (expand lits a) (expand lits b)
  | .letE b a e => .letE b (expand lits a) (expand lits e)
  | .varBind y a e => .varBind y (expand lits a) (expand lits e)
  | .assign y e => .assign y (expand lits e)
  | .pop l e => .pop l (expand lits e)
  | .stackLoad e => .stackLoad (expand lits e)
  | .stackAssign a b => .stackAssign (expand lits a) (expand lits b)
  | .stackFieldStore a i b => .stackFieldStore (expand lits a) i (expand lits b)
  | .ifE a b c => .ifE (expand lits a) (expand lits b) (expand lits c)
  | .whileE a b => .whileE (expand lits a) (expand lits b)
  | .seq a b => .seq (expand lits a) (expand lits b)
  | .binOp op a b => .binOp op (expand lits a) (expand lits b)
  | .alloc e => .alloc (expand lits e)
  | .free e => .free (expand lits e)
  | .load e => .load (expand lits e)
  | .store a b => .store (expand lits a) (expand lits b)
  | .offset a b => .offset (expand lits a) (expand lits b)
  | .struct vs es => .struct (expandVals lits vs) (expandExprs lits es)
  | .structLoad e i => .structLoad (expand lits e) i
  | .structStore y i e => .structStore y i (expand lits e)
  | .new vs es => .new (expandVals lits vs) (expandExprs lits es)
  | .fieldLoad e i => .fieldLoad (expand lits e) i
  | .fieldStore a i b => .fieldStore (expand lits a) i (expand lits b)
  | .exceptionNew name => .exceptionNew name
  | .throwE e => .throwE (expand lits e)
  | .tryE e hs cleanup => .tryE (expand lits e)
      (expandCatches lits hs) (expandCleanup lits cleanup)
  | .spawn e => .spawn (expand lits e)
  | .mutexNew => .mutexNew
  | .lockE e body => .lockE (expand lits e) (expandCleanup lits body)
  | .unlockE e => .unlockE (expand lits e)
  | .get e => .get (expand lits e)
 termination_by structural e => e
 def expandVal (lits : List (String × String)) : Val → Val
  | .lit l => .lit l
  | .recE f y e => .recE f y (expand lits e)
  | .struct vs => .struct (expandVals lits vs)
 termination_by structural w => w
 def expandVals (lits : List (String × String)) : List Val → List Val
  | [] => []
  | v :: vs => expandVal lits v :: expandVals lits vs
 termination_by structural vs => vs
 def expandExprs (lits : List (String × String)) : List Expr → List Expr
  | [] => []
  | e :: es => expand lits e :: expandExprs lits es
 termination_by structural es => es
 def expandCatches (lits : List (String × String)) : List Catch → List Catch
  | [] => []
  | .handler ts b e :: hs => .handler ts b (expand lits e) ::
      expandCatches lits hs
 termination_by structural hs => hs
 def expandCleanup (lits : List (String × String)) : Option Expr → Option Expr
  | none => none
  | some e => some (expand lits e)
 termination_by structural e => e
end

private def validBinder (lits : List (String × String)) (b : Binder) := b.all fun name =>
  (lits.lookup name).isNone && name != "uiUtf8"

mutual
private def safeBinders (lits : List (String × String)) : Expr → Bool
  | .val v => scopedVal lits v
  | .recE f x e => validBinder lits f && validBinder lits x && safeBinders lits e
  | .letE x a b => validBinder lits x && safeBinders lits a && safeBinders lits b
  | .varBind x a b => validBinder lits (some x) && safeBinders lits a && safeBinders lits b
  | .assign _ a | .pop _ a | .stackLoad a | .alloc a | .free a | .load a | .structLoad a _
  | .structStore _ _ a | .fieldLoad a _ | .throwE a | .spawn a | .unlockE a | .get a => safeBinders lits a
  | .app a b | .stackAssign a b | .stackFieldStore a _ b | .whileE a b | .seq a b
  | .binOp _ a b | .store a b | .offset a b | .fieldStore a _ b => safeBinders lits a && safeBinders lits b
  | .ifE a b c => safeBinders lits a && safeBinders lits b && safeBinders lits c
  | .tryE a hs c => safeBinders lits a && scopedCatches lits hs && scopedOpt lits c
  | .lockE a c => safeBinders lits a && scopedOpt lits c
  | .struct vs es | .new vs es => scopedVals lits vs && scopedExprs lits es
  | .var _ | .exceptionNew _ | .mutexNew => true
private def scopedVal (lits : List (String × String)) : Val → Bool
  | .lit _ => true
  | .recE f x e => validBinder lits f && validBinder lits x && safeBinders lits e
  | .struct vs => scopedVals lits vs
private def scopedVals (lits : List (String × String)) : List Val → Bool
  | [] => true
  | v :: vs => scopedVal lits v && scopedVals lits vs
private def scopedExprs (lits : List (String × String)) : List Expr → Bool
  | [] => true
  | e :: es => safeBinders lits e && scopedExprs lits es
private def scopedOpt (lits : List (String × String)) : Option Expr → Bool
  | none => true
  | some e => safeBinders lits e
private def scopedCatches (lits : List (String × String)) : List Catch → Bool
  | [] => true
  | .handler _ b e :: hs => validBinder lits b && safeBinders lits e && scopedCatches lits hs
end

structure Source (e : Expr) where
  literals : List (String × String)
  body : Expr
  reserved : ∀ p ∈ literals, p.1 = "$caption:" ++ p.2
  hygiene : safeBinders literals body = true
  expansion : expand literals body = e

def key (s : String) := "$caption:" ++ s
def fixtureSource : Source Controls.program.main where
  literals := ["Opening","Reset level","Level","Reset","Level changed","Ready"].map fun s => (key s,s)
  body := (Controls.makeProgram (fun s => .var (key s))).main
  reserved := by simp [key]
  hygiene := by decide +kernel
  expansion := by rfl

/-- Scalar bytes are copied out of the CJR heap. The host never receives an
address as the value of a string. -/
def byteVal (v : Val) : Option Int := do
  let .lit (.int n) := v | none
  guard (0 ≤ n && n ≤ 255)
  return n

structure Machine where
  core : Host.Machine
  memory : Separation.State := {}
  copied : ThreadId → List Int := fun _ => []

def initial (source : Source e) : Machine := { core := Host.initial source.body }

/-- Reconstruct the CJR primitive at the current byte-program counter. -/
def instruction (base : Loc) (op : ByteOp) : Expr :=
  let ptr := fun (p : Loc) => Expr.val (.lit (.ptr p))
  match op with
  | .write i b => .store (ptr (base+i)) (.val (.lit (.int b.toNat)))
  | .read i => .load (ptr (base+i))
  | .free => .free (ptr base)
  | .init => unitExpr -- handled at entry, before a cursor exists

def beginLiteral (m : Machine) (tid : ThreadId) (s : String) : Option Machine := do
  let (_,heap) ← baseStep (.alloc (.val (.lit (.int (capacity s))))) m.core.world.state
  return {m with
    core := {m.core with world := {m.core.world with state := heap}}
    memory := Separation.startCaption m.memory tid s
    copied := fun t => if t = tid then [] else m.copied t}

def readBack (op : ByteOp) (result : Expr) (bytes : List Int) : Option (List Int) := do
  match op with
  | .read _ =>
    let .val v := result | none
    return (← byteVal v) :: bytes
  | _ => return bytes

def byteStep (m : Machine) (tid : ThreadId) (t : Thread) (c : Separation.Cursor)
    (op : ByteOp) (rest : List ByteOp) : Option Machine := do
  let (result,heap) ← baseStep (instruction c.block.base op) m.core.world.state
  let bytes ← readBack op result (m.copied tid)
  let w := {m.core.world with state := heap}
  let w := if rest.isEmpty then putThread w tid {t with control := .eval (.val (.struct (bytes.reverse.map fun b => .lit (.int b))))} else w
  return {core := {m.core with world := w}, memory := Separation.advanceCaption m.memory tid c op rest,
          copied := fun who => if who = tid then (if rest.isEmpty then [] else bytes) else m.copied who}

def ordinary (m : Machine) (tid : ThreadId) (i : Host.Input) : Option Machine := do
  let (n,_) ← Host.transition m.core tid i
  let ev := (Host.event m.core tid m.memory.history.length).getD
    (Separation.event m.memory tid .memory [])
  let growth := (n.world.state.next - m.core.world.state.next).toNat
  return {m with core := n, memory := Separation.clientStep m.memory tid ev.action ev.accesses growth}

/-- Each scheduled step performs at most one shared-memory instruction.
Literal allocation, stores, individual host reads and finally-free can all
interleave with other threads. The shell uses the standard concurrent CEK. -/
inductive Step (source : Source e) : Machine → Machine → Prop where
  | enter (lookup : m.core.world.threads.lookup tid = some t)
      (running : t.status = .running) (atLiteral : t.control = .eval (.var name))
      (literal : source.literals.lookup name = some caption) (idle : m.memory.active tid = none)
      (active : mainResult m.core.world = none)
      (run : beginLiteral m tid caption = some n) : Step source m n
  | byte (lookup : m.core.world.threads.lookup tid = some t)
      (cursor : m.memory.active tid = some c) (pending : c.pending = op :: rest)
      (active : mainResult m.core.world = none)
      (run : byteStep m tid t c op rest = some n) : Step source m n
  | core (idle : m.memory.active tid = none) (run : ordinary m tid i = some n) : Step source m n

inductive Prefix (source : Source e) : Machine → Prop where
  | init : Prefix source (initial source)
  | step : Prefix source m → Step source m n → Prefix source n

theorem memory_step (h : Step source m n) : Separation.Step m.memory n.memory := by
  cases h with
  | enter _ _ _ _ idle _ run =>
    simp only [beginLiteral, bind, Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨_,_⟩,_,rfl⟩ := run; exact .beginText idle
  | byte _ cursor pending _ run =>
    simp only [byteStep,bind, Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨_,_⟩,_,_,_,rfl⟩ := run; exact .byte cursor pending
  | core _ run =>
    simp only [ordinary,bind, Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
    obtain ⟨⟨_,_⟩,_,rfl⟩ := run; exact .caller

theorem memory_reach (r : Prefix source m) : Separation.Reach m.memory := by
  induction r with
  | init => exact .initial
  | step _ h ih => exact .step ih (memory_step h)

end Cjr.Webview.Linked

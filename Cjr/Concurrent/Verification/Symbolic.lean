import Lean
import Cjr.Exceptions.Examples
import Cjr.Concurrent.Semantics
namespace Cjr.Concurrent.Verification
open Lean
deriving instance ToExpr for StackId
deriving instance ToExpr for RawId
deriving instance ToExpr for ObjId
deriving instance ToExpr for ExceptionDecl
deriving instance ToExpr for ExceptionId
deriving instance ToExpr for FutureId
deriving instance ToExpr for MutexId
deriving instance ToExpr for ThreadId
deriving instance ToExpr for BinOp
deriving instance ToExpr for Lit
deriving instance ToExpr for Val, Cjr.Expr, Catch
deriving instance ToExpr for CtxItem
deriving instance ToExpr for State
deriving instance ToExpr for Exceptions.Completion
deriving instance ToExpr for Exceptions.Control
deriving instance ToExpr for Exceptions.Frame
deriving instance ToExpr for Status
deriving instance ToExpr for Thread
deriving instance ToExpr for Future
deriving instance ToExpr for Mutex
deriving instance ToExpr for World
deriving instance ToExpr for Race.Cell
deriving instance ToExpr for Race.Kind
deriving instance ToExpr for Race.Access
deriving instance ToExpr for Race.Action
deriving instance ToExpr for Race.Event

open Lean.Meta Lean.Elab.Tactic

namespace Symbolic

/-- Numeric tokens are search-time names for symbolic integers. Only the
decoded expressions occur in kernel certificates. In particular, execution
does not assume the input integers are distinct. -/
structure Symbols where
  values : Std.HashMap Int Lean.Expr := {}
  ids : Std.HashMap Lean.Expr Int := {}

private def token (i : Nat) : Int := -(1000000000 + (i : Int))

private def intern (syms : Symbols) (v : Lean.Expr) : Int × Symbols := Id.run do
  if let some i := syms.ids[v]? then return (i,syms)
  let i := token syms.ids.size
  return (i,⟨syms.values.insert i v, syms.ids.insert v i⟩)

def symbolicAdvance (syms : Symbols) (base : World) (k : ThreadId) (t : Thread) :
    Option World × Symbols := Id.run do
  let result := advance base k t
  let some p := result | return (result,syms)
  let .running := t.status | return (result,syms)
  let .eval (.binOp op (.val (.lit (.int a))) (.val (.lit (.int b)))) := t.control
    | return (result,syms)
  if !syms.values.contains a && !syms.values.contains b then return (result,syms)
  let f ← match op with
    | .plus => pure (mkConst ``Int.add)
    | .minus => pure (mkConst ``Int.sub)
    | _ => return (result,syms)
  let v := mkApp2 f (syms.values[a]?.getD (toExpr a)) (syms.values[b]?.getD (toExpr b))
  let (i,syms) := intern syms v
  let ts := p.threads.map fun (who,u) => (who,{u with control := .eval (.val (.lit (.int i)))})
  return (some {p with threads := ts},syms)

private def abstractValue (args : Array Lean.Expr) (type value : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  return (← mkForallFVars args type, ← mkLambdaFVars args value)

def mkData (args : Array Lean.Expr) (type value : Lean.Expr) : MetaM Lean.Expr := do
  let name ← mkAuxDeclName `data
  let (type,value) ← abstractValue args type value
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkAppN (mkConst name) args

def mkFact (args : Array Lean.Expr) (type value : Lean.Expr) : MetaM Lean.Expr := do
  let name ← mkAuxDeclName `certificate
  let (type,value) ← abstractValue args type value
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkAppN (mkConst name) args

def decodeLits (lits : Std.HashMap Lean.Expr Lean.Expr) (x : Lean.Expr) : Lean.Expr :=
  if lits.isEmpty then x else x.replace fun sub => lits[sub]?

def inputs (e : Lean.Expr) : MetaM (Array Lean.Expr × Symbols × Cjr.Expr) := do
  let args := (← getLCtx).getFVarIds.map mkFVar |>.filter fun v => e.containsFVar v.fvarId!
  let mut symbols : Symbols := {}
  let mut codes := #[]
  for arg in args do
    unless ← isDefEq (← inferType arg) (mkConst ``Int) do throwError "expected an integer input"
    let (code, next) := intern symbols arg
    symbols := next
    codes := codes.push (toExpr code)
  let value ← unsafe evalExpr Cjr.Expr (mkConst ``Cjr.Expr) (e.replaceFVars args codes)
  return (args,symbols,value)

def literals (symbols : Symbols) : Std.HashMap Lean.Expr Lean.Expr :=
  symbols.values.toList.foldl (init := {}) fun m (i,v) =>
    m.insert (toExpr (Lit.int i)) (mkApp (mkConst ``Lit.int) v)

end Symbolic
end Cjr.Concurrent.Verification

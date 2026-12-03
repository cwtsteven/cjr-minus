import Cjr.Syntax

namespace Cjr.Concurrent.Captures

structure Binding where
  mutable : Bool := false
  tainted : Bool := false
  deriving Repr
abbrev Env := List (String × Binding)

def lookup (env : Env) (x : String) : Binding :=
  ((env.find? (fun p => p.1 == x)).map Prod.snd).getD {}
def bind (env : Env) (x : Binder) (info : Binding := {}) : Env :=
  match x with | none => env | some x => (x,info) :: env

def removeBound (names : List String) (binders : List Binder) : List String :=
  names.filter (fun x => !(binders.any (fun b => b == some x)))
def unsafeNames (env : Env) (names : List String) : List String :=
  names.filter (fun x => let b := lookup env x; b.mutable || b.tainted)

structure Analysis where
  free : List String := []
  tainted : Bool := false
  errors : List String := []
  stackFree : Bool := true
  deriving Repr

def combine (a b : Analysis) : Analysis :=
  ⟨a.free ++ b.free, a.tainted || b.tainted, a.errors ++ b.errors, a.stackFree && b.stackFree⟩

def bindBody (init body : Analysis) (binder : Binder) : Analysis :=
  {body with free := init.free ++ removeBound body.free [binder],
             errors := init.errors ++ body.errors, stackFree := init.stackFree && body.stackFree}

mutual
/-- Lexical validation runs before substitution. Immutable snapshots do not inherit
the mutability of the source binding; closure aliases retain capture taint. -/
def analyze (env : Env) (e : Expr) : Analysis :=
  match e with
  | .val v => analyzeVal env v
  | .var x => {free := [x], tainted := (lookup env x).tainted}
  | .recE f x body =>
    let a := analyze (bind (bind env f) x) body
    let free := removeBound a.free [f,x]
    let tainted := !(unsafeNames env free).isEmpty
    let a := if f.isSome && tainted then analyze (bind (bind env f {tainted := true}) x) body else a
    {a with free := free, tainted := tainted}
  | .letE x init body =>
    let a := analyze env init
    bindBody a (analyze (bind env x {tainted := a.tainted}) body) x
  | .varBind x init body =>
    let a := analyze env init
    bindBody a (analyze (bind env (some x) {mutable := true, tainted := a.tainted}) body) (some x)
  | .spawn body =>
    let a := analyze env body
    let bad := unsafeNames env a.free
    {a with
      tainted := false
      errors := (bad.map ("spawn captures mutable local or capturing closure: " ++ ·)) ++ a.errors}
  | .tryE body hs cleanup => combine (combine (analyze env body) (analyzeCatches env hs)) (analyzeCleanup env cleanup)
  | .mutexNew | .exceptionNew _ => {}
  | .unlockE e => {analyze env e with tainted := false}
  | .lockE e body =>
    let b := analyzeCleanup env body
    {combine (analyze env e) b with tainted := b.tainted}
  | .assign x e | .structStore x _ e =>
    let a := analyze env e
    {a with free := x :: a.free, tainted := false}
  | .pop _ e => {analyze env e with stackFree := false}
  | .stackLoad e | .alloc e | .free e | .load e | .structLoad e _ | .fieldLoad e _ |
      .throwE e | .get e => analyze env e
  | .app a b | .stackAssign a b | .stackFieldStore a _ b | .whileE a b |
      .binOp _ a b | .store a b | .offset a b | .fieldStore a _ b => combine (analyze env a) (analyze env b)
  | .seq a b =>
    let left := analyze env a
    let right := analyze env b
    {combine left right with tainted := right.tainted}
  | .ifE a b c => combine (analyze env a) (combine (analyze env b) (analyze env c))
  | .struct vs es | .new vs es => combine (analyzeVals env vs) (analyzeExprs env es)
termination_by structural e

def analyzeVal (env : Env) (v : Val) : Analysis :=
  match v with
  | .lit (.stack _) => {stackFree := false}
  | .lit _ => {}
  | .recE f x body =>
    let a := analyze (bind (bind env f) x) body
    let free := removeBound a.free [f,x]
    let tainted := !(unsafeNames env free).isEmpty
    let a := if f.isSome && tainted then analyze (bind (bind env f {tainted := true}) x) body else a
    {a with free := free, tainted := tainted}
  | .struct vs => analyzeVals env vs
termination_by structural v

def analyzeVals (env : Env) (vs : List Val) : Analysis :=
  match vs with | [] => {} | v :: vs => combine (analyzeVal env v) (analyzeVals env vs)
termination_by structural vs

def analyzeExprs (env : Env) (es : List Expr) : Analysis :=
  match es with | [] => {} | e :: es => combine (analyze env e) (analyzeExprs env es)
termination_by structural es

def analyzeCatches (env : Env) (hs : List Catch) : Analysis :=
  match hs with
  | [] => {}
  | .handler _ x body :: hs =>
    let a := analyze (bind env x) body
    combine {a with free := removeBound a.free [x]} (analyzeCatches env hs)
termination_by structural hs

def analyzeCleanup (env : Env) (cleanup : Option Expr) : Analysis :=
  match cleanup with | none => {} | some e => analyze env e
termination_by structural cleanup
end

def check (e : Expr) : List String := (analyze [] e).errors
def stackFree (e : Expr) : Bool := (analyze [] e).stackFree

end Cjr.Concurrent.Captures

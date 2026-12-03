import Cjr.Properties
import Cjr.Exceptions.Types

namespace Cjr.Exceptions

inductive Completion where
  | returned (value : Val)
  | raised (exn : ExceptionId)
  deriving Repr

inductive Control where
  | eval (expr : Expr)
  | complete (result : Completion)
  deriving Repr

/-- Frames are innermost first. A selected handler is replaced by ensure, so a
throw in its body cannot enter a sibling catch. -/
inductive Frame where
  | ordinary (context : CtxItem)
  | throwing
  | handler (clauses : List Catch) (cleanup : Option Expr)
  | ensure (cleanup : Option Expr)
  | finally (pending : Completion)
  deriving Repr

structure Config where
  control : Control
  frames : List Frame := []
  state : State
  deriving Repr

def start (expr : Expr) (state : State) : Config := ⟨.eval expr, [], state⟩

def clean (pending : Completion) (cleanup : Option Expr) (frames : List Frame) (s : State) : Config :=
  match cleanup with
  | none => ⟨.complete pending, frames, s⟩
  | some e => ⟨.eval e, .finally pending :: frames, s⟩

def unwindState (k : CtxItem) (s : State) : State :=
  match k with
  | .popCtx l => {s with stack := s.stack.erase l}
  | _ => s

/-- The executable machine shares ordinary head rules with the existing evaluator.
Exceptions use explicit completion and cleanup, never an ordinary result value. -/
def step (c : Config) : Option Config :=
  match c with
  | ⟨.eval (.val v), fs, s⟩ => some ⟨.complete (.returned v), fs, s⟩
  | ⟨.eval (.exceptionNew name), fs, s⟩ =>
    if knownType s.exceptionTypes name && (s.exceptions.lookup ⟨s.nextException⟩).isNone then
      some ⟨.complete (.returned (.lit (.exception ⟨s.nextException⟩))), fs,
        {s with exceptions := s.exceptions.insert ⟨s.nextException⟩ name,
                nextException := s.nextException + 1}⟩
    else none
  | ⟨.eval (.throwE e), fs, s⟩ => some ⟨.eval e, .throwing :: fs, s⟩
  | ⟨.eval (.tryE e hs cleanup), fs, s⟩ =>
    if (hs.isEmpty && cleanup.isNone) || !validCatchTypes s.exceptionTypes hs then none
    else some ⟨.eval e, .handler hs cleanup :: fs, s⟩
  | ⟨.eval e, fs, s⟩ =>
    match baseStep e s with
    | some (e', t) => some ⟨.eval e', fs, t⟩
    | none => match decompose e with
      | ([], _) => none
      | (k :: ks, r) => some ⟨.eval r, ((k :: ks).reverse.map Frame.ordinary) ++ fs, s⟩
  | ⟨.complete _, [], _⟩ => none
  | ⟨.complete (.returned v), .ordinary k :: fs, s⟩ =>
    some ⟨.eval (fillItem k (.val v)), fs, s⟩
  | ⟨.complete (.raised exn), .ordinary k :: fs, s⟩ =>
    some ⟨.complete (.raised exn), fs, unwindState k s⟩
  | ⟨.complete (.returned (.lit (.exception exn))), .throwing :: fs, s⟩ =>
    if (s.exceptions.lookup exn).isSome then some ⟨.complete (.raised exn), fs, s⟩ else none
  | ⟨.complete (.returned _), .throwing :: _, _⟩ => none
  | ⟨.complete (.raised exn), .throwing :: fs, s⟩ => some ⟨.complete (.raised exn), fs, s⟩
  | ⟨.complete (.returned v), .handler _ cleanup :: fs, s⟩ => some (clean (.returned v) cleanup fs s)
  | ⟨.complete (.raised exn), .handler hs cleanup :: fs, s⟩ => do
    let name ← s.exceptions.lookup exn
    match select s.exceptionTypes name exn hs with
    | some body => some ⟨.eval body, .ensure cleanup :: fs, s⟩
    | none => some (clean (.raised exn) cleanup fs s)
  | ⟨.complete result, .ensure cleanup :: fs, s⟩ => some (clean result cleanup fs s)
  | ⟨.complete (.returned _), .finally pending :: fs, s⟩ => some ⟨.complete pending, fs, s⟩
  | ⟨.complete (.raised exn), .finally _ :: fs, s⟩ => some ⟨.complete (.raised exn), fs, s⟩

/-- Independent operational rules for the machine, including administrative
transitions. The relation does not call the executable machine step. -/
inductive Step : Config → Config → Prop where
  | value : Step ⟨.eval (.val v), fs, s⟩ ⟨.complete (.returned v), fs, s⟩
  | newException (known : knownType s.exceptionTypes name = true)
      (fresh : s.exceptions.lookup ⟨s.nextException⟩ = none) :
      Step ⟨.eval (.exceptionNew name), fs, s⟩
        ⟨.complete (.returned (.lit (.exception ⟨s.nextException⟩))), fs,
          {s with exceptions := s.exceptions.insert ⟨s.nextException⟩ name,
                  nextException := s.nextException + 1}⟩
  | throwOperand : Step ⟨.eval (.throwE e), fs, s⟩ ⟨.eval e, .throwing :: fs, s⟩
  | enterTry (valid : hs ≠ [] ∨ cleanup ≠ none)
      (types : validCatchTypes s.exceptionTypes hs = true) :
      Step ⟨.eval (.tryE e hs cleanup), fs, s⟩ ⟨.eval e, .handler hs cleanup :: fs, s⟩
  | core (head : BaseStep e s e' t) : Step ⟨.eval e, fs, s⟩ ⟨.eval e', fs, t⟩
  | decompose (parts : Cjr.decompose e = (k :: ks, r)) :
      Step ⟨.eval e, fs, s⟩ ⟨.eval r, (ks.map Frame.ordinary).reverse ++ .ordinary k :: fs, s⟩
  | resume : Step ⟨.complete (.returned v), .ordinary k :: fs, s⟩ ⟨.eval (fillItem k (.val v)), fs, s⟩
  | unwind : Step ⟨.complete (.raised exn), .ordinary k :: fs, s⟩
      ⟨.complete (.raised exn), fs, unwindState k s⟩
  | raise (present : (s.exceptions.lookup exn).isSome = true) :
      Step ⟨.complete (.returned (.lit (.exception exn))), .throwing :: fs, s⟩
        ⟨.complete (.raised exn), fs, s⟩
  | throwRaised : Step ⟨.complete (.raised exn), .throwing :: fs, s⟩ ⟨.complete (.raised exn), fs, s⟩
  | tryReturn : Step ⟨.complete (.returned v), .handler hs cleanup :: fs, s⟩ (clean (.returned v) cleanup fs s)
  | caught (lookup : s.exceptions.lookup exn = some name)
      (chosen : select s.exceptionTypes name exn hs = some body) :
      Step ⟨.complete (.raised exn), .handler hs cleanup :: fs, s⟩ ⟨.eval body, .ensure cleanup :: fs, s⟩
  | uncaught (lookup : s.exceptions.lookup exn = some name)
      (chosen : select s.exceptionTypes name exn hs = none) :
      Step ⟨.complete (.raised exn), .handler hs cleanup :: fs, s⟩ (clean (.raised exn) cleanup fs s)
  | ensure : Step ⟨.complete result, .ensure cleanup :: fs, s⟩ (clean result cleanup fs s)
  | finallyReturn : Step ⟨.complete (.returned v), .finally pending :: fs, s⟩ ⟨.complete pending, fs, s⟩
  | finallyRaise : Step ⟨.complete (.raised exn), .finally pending :: fs, s⟩ ⟨.complete (.raised exn), fs, s⟩

inductive Steps : Config → Config → Prop where
  | refl : Steps c c
  | cons : Step c d → Steps d e → Steps c e

inductive RunResult where
  | done (value : Val) (state : State)
  | raised (exn : ExceptionId) (state : State)
  | stuck (config : Config)
  | timeout (config : Config)
  | invalidDeclarations
  deriving Repr

def runConfig : Nat → Config → RunResult
  | _, ⟨.complete (.returned v), [], s⟩ => .done v s
  | _, ⟨.complete (.raised exn), [], s⟩ => .raised exn s
  | 0, c => .timeout c
  | n+1, c => match step c with
    | none => .stuck c
    | some d => runConfig n d

def run (fuel : Nat) (expr : Expr) (state : State := stateInit) : RunResult :=
  if validDeclarations state.exceptionTypes then runConfig fuel (start expr state)
  else .invalidDeclarations

end Cjr.Exceptions

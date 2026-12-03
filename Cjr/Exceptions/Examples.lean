import Cjr.Exceptions.Properties
import Cjr.Cangjie.Emit

namespace Cjr.Exceptions.Examples

def declarations : List ExceptionDecl :=
  [⟨"ParentException", "Exception"⟩, ⟨"FirstException", "ParentException"⟩,
   ⟨"SecondException", "Exception"⟩]
def initial : State := {stateInit with exceptionTypes := declarations}
def int (n : Int) : Expr := .val (.lit (.int n))
def unit : Expr := .val (.lit .unit)
def first : Expr := .exceptionNew "FirstException"
def second : Expr := .exceptionNew "SecondException"
def throwFirst : Expr := .throwE first
def add (a b : Expr) : Expr := .binOp .plus a b
def digit (n : Int) : Expr := .assign "count" (add (.binOp .mul (.var "count") (int 10)) (int n))
def same (a b : Expr) : Expr := .ifE (.binOp .refEq a b) (int 1) (int 0)
def typed (name : String) (body : Expr) : Catch := .handler [name] none body

def catchOrder : Expr := .tryE throwFirst
  [typed "ParentException" (int 7), typed "FirstException" (int 99)] none

def alternatives : Expr := .tryE (.throwE second)
  [.handler ["FirstException", "SecondException"] none (int 11)] none

def wildcard : Expr := .tryE throwFirst [.handler [] none (int 12)] none

def finallyValue : Expr := .varBind "count" (int 0)
  (.letE (some "result") (.tryE (int 7) [] (some (.assign "count" (int 1))))
    (add (.var "result") (.var "count")))

def finallyThrow : Expr := .letE (some "original") second
  (.tryE (.tryE throwFirst [] (some (.throwE (.var "original"))))
    [.handler ["SecondException"] (some "e") (same (.var "e") (.var "original"))] none)

def finallyOverridesValue : Expr := .tryE (.tryE (int 9) [] (some (.throwE second)))
  [typed "SecondException" (int 1)] none

def siblingCatch : Expr := .varBind "count" (int 0)
  (.tryE (.tryE throwFirst
    [typed "FirstException" (.throwE second), typed "SecondException" (int 99)]
    (some (.assign "count" (int 1))))
    [typed "SecondException" (add (.var "count") (int 10))] none)

def rethrow : Expr := .letE (some "original") first
  (.tryE (.tryE (.throwE (.var "original"))
    [.handler ["ParentException"] (some "e") (.throwE (.var "e"))] none)
    [.handler ["FirstException"] (some "e") (same (.var "e") (.var "original"))] none)

def nestedCleanup : Expr := .varBind "count" (int 0)
  (.seq (.tryE (.tryE throwFirst [] (some (digit 1)))
    [typed "FirstException" (digit 2)] (some (digit 3))) (.var "count"))

def throwOperand : Expr := .varBind "count" (int 0)
  (.tryE (.throwE (.seq (.assign "count" (int 1)) first))
    [typed "FirstException" (.var "count")] none)

def functionThrow : Expr := .letE (some "original") first
  (.tryE (.app (.recE none (some "x") (.throwE (.var "x"))) (.var "original"))
    [.handler [] (some "e") (same (.var "e") (.var "original"))] none)

def localCleanup : Expr := .tryE (.varBind "local" (int 3) throwFirst)
  [typed "FirstException" (int 7)] none

def handlerShadow : Expr := .varBind "e" (int 5)
  (.letE (some "result") (.tryE throwFirst [.handler [] (some "e") (int 9)]
    (some (.assign "e" (add (.var "e") (int 1)))))
    (add (.var "result") (.var "e")))

def finallySkipsCatch : Expr := .tryE
  (.tryE (int 0) [typed "SecondException" (int 100)] (some (.throwE second)))
  [typed "SecondException" (int 1)] none

def strictAnd : Expr := .ifE
  (.tryE (.binOp .and (.val (.lit (.bool false))) throwFirst)
    [typed "FirstException" (.val (.lit (.bool true)))] none) (int 1) (int 0)

def closureCatch : Expr := .app
  (.tryE throwFirst [.handler [] (some "caught")
    (.recE none none (.tryE (.throwE (.var "caught")) [typed "FirstException" (int 13)] none))] none) unit

def programs : List (String × Expr × Int) :=
  [("catch_order", catchOrder, 7), ("alternatives", alternatives, 11),
   ("wildcard", wildcard, 12), ("finally_value", finallyValue, 8),
   ("finally_throw", finallyThrow, 1), ("finally_overrides_value", finallyOverridesValue, 1),
   ("sibling_catch", siblingCatch, 11), ("rethrow", rethrow, 1),
   ("nested_cleanup", nestedCleanup, 123), ("throw_operand", throwOperand, 1),
   ("function_throw", functionThrow, 1), ("local_cleanup", localCleanup, 7),
   ("handler_shadow", handlerShadow, 15), ("finally_skips_catch", finallySkipsCatch, 1),
   ("strict_and", strictAnd, 1), ("closure_catch", closureCatch, 13)]

def sourceProgram (body : Expr) : Cangjie.Prog :=
  {exceptionTypes := declarations,
   fns := [{name := "runCase", body := body, ret := "Int64"}],
   main := .seq (.app (.recE none none body) unit) unit}

def returns (e : Expr) (n : Int) : Bool :=
  match run 2000 e initial with
  | .done (.lit (.int result)) s => result == n && s.stack.isEmpty
  | _ => false

/-- Kernel-reduced examples, in addition to executable acceptance checks. -/
example : returns nestedCleanup 123 = true := by decide
example : returns rethrow 1 = true := by decide
example : returns handlerShadow 15 = true := by decide
example : returns finallyThrow 1 = true := by decide

end Cjr.Exceptions.Examples

import Cjr.Concurrent.Examples.Common

namespace Cjr.Concurrent.Examples.ParallelSum
open Exceptions.Examples (int)

/-- Workers write to distinct fields of the same object. The early-read
variant moves just the right field read ahead of its successful get. -/
private def sum (early : Bool) : Expr :=
  let slots := Expr.var "slots"
  let left := Expr.fieldStore slots 0 (.binOp .plus (int 1) (int 2))
  let right := Expr.fieldStore slots 1 (.binOp .plus (int 3) (int 4))
  let readRight := Expr.fieldLoad slots 1
  let total := Expr.binOp .plus (.fieldLoad slots 0) (.var "r")
  let finish := if early then
      Expr.letE (some "r") readRight (.seq (getVar "b") total)
    else
      Expr.seq (getVar "b") (.letE (some "r") readRight total)
  .letE (some "slots") (.new [] [int 0, int 0])
    (bindFuture "a" left (bindFuture "b" right (.seq (getVar "a") finish)))

def joined := sum false
def earlyRead := sum true

end Cjr.Concurrent.Examples.ParallelSum

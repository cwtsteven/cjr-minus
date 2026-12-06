import Cjr.Concurrent.Examples.Common

namespace Cjr.Concurrent.Examples.ParallelSum
open Exceptions.Examples (int)

/-- Workers write to distinct fields of the same object. The early-read
variant moves just the right field read ahead of its successful get. -/
def sum (early : Bool) (initialLeft initialRight a b c d : Int) : Expr :=
  let slots := Expr.var "slots"
  let left := Expr.fieldStore slots 0 (.binOp .plus (int a) (int b))
  let right := Expr.fieldStore slots 1 (.binOp .plus (int c) (int d))
  let readRight := Expr.fieldLoad slots 1
  let total := Expr.binOp .plus (.fieldLoad slots 0) (.var "r")
  let finish := if early then
      Expr.letE (some "r") readRight (.seq (getVar "b") total)
    else
      Expr.seq (getVar "b") (.letE (some "r") readRight total)
  .letE (some "slots") (.new [] [int initialLeft, int initialRight])
    (bindFuture "a" left (bindFuture "b" right (.seq (getVar "a") finish)))

def joined := sum false 0 0 1 2 3 4
def earlyRead := sum true 0 0 1 2 3 4

end Cjr.Concurrent.Examples.ParallelSum

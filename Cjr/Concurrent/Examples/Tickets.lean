import Cjr.Concurrent.Examples.Common

namespace Cjr.Concurrent.Examples.Tickets
open Exceptions.Examples (int)

/-- Return the old counter and advance it. Splitting the critical section still
protects every access, but another worker can obtain the same ticket. -/
private def nextTicket (split : Bool) (increment : Int) : Expr :=
  let counter := Expr.var "counter"
  let read := Expr.fieldLoad counter 0
  let write := Expr.fieldStore counter 0 (.binOp .plus (.var "old") (int increment))
  let locked := fun e => Expr.lockE (.var "mutex") (some e)
  if split then
    .letE (some "old") (locked read) (.seq (locked write) (.var "old"))
  else
    locked (.letE (some "old") read (.seq write (.var "old")))

/-- Both tickets in worker order, followed by the final counter. -/
def dispense (split : Bool) (initial increment : Int) : Expr :=
  let worker := nextTicket split increment
  .letE (some "counter") (.new [] [int initial]) (.letE (some "mutex") .mutexNew
    (bindFuture "a" worker (bindFuture "b" worker
      (.struct [] [getVar "a", getVar "b", .fieldLoad (.var "counter") 0]))))

def atomic := dispense false 0 1
def splitLock := dispense true 0 1

end Cjr.Concurrent.Examples.Tickets

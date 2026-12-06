import Cjr.Concurrent.Examples.Common

namespace Cjr.Concurrent.Examples.Transfer
open Exceptions.Examples (int)

private def transfer (src dst firstLock secondLock : String) (amount : Int) : Expr :=
  let balance := fun name => Expr.fieldLoad (.var name) 0
  let debit := Expr.fieldStore (.var src) 0 (.binOp .minus (balance src) (int amount))
  let credit := Expr.fieldStore (.var dst) 0 (.binOp .plus (balance dst) (int amount))
  .lockE (.var firstLock) (some (.lockE (.var secondLock) (some (.seq debit credit))))

/-- Transfer 3 from A to B and 1 back. Only the reverse transfer's lock
order changes in the source-first variant. Both workers are joined. -/
def accounts (sourceFirst : Bool) (initialA initialB forwardAmount backwardAmount : Int) : Expr :=
  let forward := transfer "A" "B" "lockA" "lockB" forwardAmount
  let backward := if sourceFirst then transfer "B" "A" "lockB" "lockA" backwardAmount
    else transfer "B" "A" "lockA" "lockB" backwardAmount
  let balances := Expr.struct [] [.fieldLoad (.var "A") 0, .fieldLoad (.var "B") 0]
  let workers := bindFuture "a" forward (bindFuture "b" backward
    (.seq (getVar "a") (.seq (getVar "b") balances)))
  .letE (some "A") (.new [] [int initialA]) (.letE (some "B") (.new [] [int initialB])
    (.letE (some "lockA") .mutexNew (.letE (some "lockB") .mutexNew workers)))

def ordered := accounts false 10 10 3 1
def sourceFirst := accounts true 10 10 3 1

end Cjr.Concurrent.Examples.Transfer

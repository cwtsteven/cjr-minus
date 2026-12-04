import Cjr.Concurrent.Examples.Tickets
import Cjr.Concurrent.Examples.ParallelSum
import Cjr.Concurrent.Examples.Transfer

namespace Cjr.Concurrent.Examples.Native
open Cjr.Cangjie (Decl Prog)

/-- Supply native field names and result types for the existing untyped terms. -/
private def program (body : Expr) (object : Decl) (result : Option Decl := none) : Prog :=
  {classes := [object], structs := result.toList,
   fns := [{name := "runCase", body := body, ret := (result.map (·.name)).getD "Int64"}],
   main := .seq body unitExpr}

def programs : List (String × Prog) :=
  let counter : Decl := ⟨"Counter", [("value", "Int64")]⟩
  let tickets : Decl := ⟨"Tickets", [("first", "Int64"), ("second", "Int64"), ("count", "Int64")]⟩
  let slots : Decl := ⟨"Slots", [("left", "Int64"), ("right", "Int64")]⟩
  let account : Decl := ⟨"Account", [("balance", "Int64")]⟩
  let balances : Decl := ⟨"Balances", [("a", "Int64"), ("b", "Int64")]⟩
  [("tickets_atomic", program Tickets.atomic counter tickets),
   ("tickets_split_lock", program Tickets.splitLock counter tickets),
   ("sum_joined", program ParallelSum.joined slots),
   ("sum_early_read", program ParallelSum.earlyRead slots),
   ("transfer_ordered", program Transfer.ordered account balances),
   ("transfer_source_first", program Transfer.sourceFirst account balances)]

end Cjr.Concurrent.Examples.Native

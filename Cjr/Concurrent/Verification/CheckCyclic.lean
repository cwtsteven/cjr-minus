import Cjr.Concurrent.Verification.Cyclic
import Cjr.Concurrent.Verification.Symbolic
namespace Cjr.Concurrent.Verification
open Lean Lean.Meta Lean.Elab.Tactic Symbolic

deriving instance ToExpr for Position

private def nextPositions (policy : Option Scheduler) (p : Position) : Except String (List Position) := do
  if (mainResult p.world).isSome then return []
  let cs := enabled p.world
  if cs.isEmpty then throw "blocked or stuck in a graph of running positions"
  (picks policy p cs).mapM fun k => do
    let some (.ok (n,tr)) := checkedStep p.trace k p.world | throw "unsuccessful choice"
    return ⟨k,n,tr⟩

private partial def graphOf (policy : Option Scheduler) (todo : List Position)
    (seen : Std.HashMap Lean.Expr Nat) (nodes : Array Position) :
    Except String (Std.HashMap Lean.Expr Nat × Array Position) := do
  let p :: rest := todo | return (seen,nodes)
  let key := toExpr p
  if seen.contains key then return ← graphOf policy rest seen nodes
  let next ← nextPositions policy p
  graphOf policy (next ++ rest) (seen.insert key nodes.size) (nodes.push p)

private def both (a b : Lean.Expr) : MetaM Lean.Expr :=
  return mkApp4 (mkConst ``And.intro) (← inferType a) (← inferType b) a b

private def payload (w : World) (h : List Race.Event) :
    Option (Except Diagnostic (World × List Race.Event)) := some (.ok (w,h))

/-- Finite invariant checking for closed programs with reachable cycles. -/
elab "certify_invariant" " with " solve:tacticSeq : tactic => do
  let goal ← getMainGoal
  let_expr PartialOutcomes e pol post := ← instantiateMVars (← goal.getType)
    | throwError "expected a PartialOutcomes goal"
  let program ← unsafe evalExpr Cjr.Expr (mkConst ``Cjr.Expr) e
  let policy ← unsafe evalExpr (Option Scheduler) (mkApp (mkConst ``Option [.zero]) (mkConst ``Scheduler)) pol
  let .ok (ids,nodes) := graphOf policy [⟨⟨0⟩,start program Exceptions.Examples.initial,[]⟩] {} #[]
    | throwError "could not close the selected graph"
  let terms ← nodes.mapM fun n => mkData #[] (mkConst ``Position) (toExpr n)
  let graph ← mkData #[] (← mkAppM ``List #[mkConst ``Position]) (← mkListLit (mkConst ``Position) terms.toList)
  let mut rows := mkConst ``True.intro
  let mut atIdx := nodes.size
  for p in nodes.reverse do
    atIdx := atIdx - 1
    let source := terms[atIdx]!
    let mut row := mkConst ``True.intro
    if let some c := mainResult p.world then
      let o := match c with
        | .returned v => mkApp (mkConst ``Outcome.returned) (toExpr v)
        | .raised x => mkApp (mkConst ``Outcome.raised) (toExpr x)
      let g ← mkFreshExprSyntheticOpaqueMVar (mkApp post o)
      let saved ← getGoals
      setGoals [g.mvarId!]
      evalTactic solve
      unless (← getGoals).isEmpty do throwError "unproved terminal outcome"
      setGoals saved
      row ← instantiateMVars g
    else
      let .ok qs := nextPositions policy p | throwError "inconsistent graph"
      for q in qs.reverse do
        let i := ids[toExpr q]!
        let dest := terms[i]!
        let k := toExpr q.prev
        let found ← mkEqRefl (← mkAppM ``some #[dest])
        let hit ← mkEqRefl (mkApp2 (mkConst ``payload) (mkApp (mkConst ``Position.world) dest)
          (mkApp (mkConst ``Position.trace) dest))
        row ← both (mkAppN (mkConst ``edgeAt) #[graph,source,dest,k,toExpr i,found,← mkEqRefl k,hit]) row
    let checked ← mkFact #[] (mkAppN (mkConst ``Row) #[graph,pol,post,source]) row
    rows ← both checked rows
  goal.assign (mkAppN (mkConst ``fromGraph) #[e,pol,post,graph,rows,← mkEqRefl (← mkAppM ``some #[terms[0]!]),
    ← mkEqRefl (toExpr ([] : List String))])
  replaceMainGoal []

end Cjr.Concurrent.Verification

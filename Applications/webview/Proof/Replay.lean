import Lean
import HostPrefix

namespace Cjr.Webview.Host
open Concurrent Lean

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

deriving instance ToExpr for Op
deriving instance ToExpr for Input
deriving instance ToExpr for Session
deriving instance ToExpr for Machine
deriving instance ToExpr for RunState

/-- A checkpoint contains its kernel-checked reachability proof. -/
structure Checkpoint (start : RunState) where
  state : RunState
  reachable : Prefix start state

open Lean.Meta Lean.Elab.Term

/-- Reflection chooses intermediate terms only. Each group of four real
machine steps is checked by definitional equality in the kernel. -/
unsafe def replayImpl (s stop tid inp fuel : Lean.Expr) : TermElabM Lean.Expr := do
  let start ← evalExpr RunState (mkConst ``RunState) s
  let halt ← evalExpr (RunState → Bool) (← mkArrow (mkConst ``RunState) (mkConst ``Bool)) stop
  let who ← evalExpr ThreadId (mkConst ``ThreadId) tid
  let input ← evalExpr Input (mkConst ``Input) inp
  let n ← evalExpr Nat (mkConst ``Nat) fuel
  let mut previous := s
  let mut current := start
  let mut proof ← mkAppOptM ``Prefix.refl #[some s]
  for j in [:((n+3)/4)] do
    if halt current || (advanceWith current who input).isNone then break
    let count := min 4 (n - 4*j)
    current := stepsUntil halt who input count current
    let data ← mkAuxDefinition (← mkAuxDeclName `checkpoint) (mkConst ``RunState) (toExpr current) (compile := true)
    let localProof ← mkAppM ``stepsUntil_prefix #[stop,tid,inp,toExpr count,previous]
    let localProof ← mkAuxTheorem (← mkAppM ``Prefix #[previous,data]) localProof
    proof ← mkAppM ``Prefix.trans #[proof,localProof]
    previous := data
  return ← mkAppOptM ``Checkpoint.mk #[some s,some previous,some proof]

syntax (name := replaySyntax) "replay% " term:max term:max term:max term:max term:max : term
@[term_elab replaySyntax] unsafe def elabReplay : TermElab := fun stx _ => do
  let s ← elabTermAndSynthesize stx[1] (some (mkConst ``RunState))
  let stop ← elabTermAndSynthesize stx[2] (some (← mkArrow (mkConst ``RunState) (mkConst ``Bool)))
  let tid ← elabTermAndSynthesize stx[3] (some (mkConst ``ThreadId))
  let inp ← elabTermAndSynthesize stx[4] (some (mkConst ``Input))
  let n ← elabTermAndSynthesize stx[5] (some (mkConst ``Nat))
  replayImpl (← instantiateMVars s) (← instantiateMVars stop) (← instantiateMVars tid)
    (← instantiateMVars inp) (← instantiateMVars n)
end Cjr.Webview.Host

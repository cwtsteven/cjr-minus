import Cjr.Concurrent.Verification.LocalSteps
import Cjr.Concurrent.Verification.Symbolic

namespace Cjr.Concurrent.Verification
open Lean Lean.Meta Lean.Elab.Tactic Symbolic

deriving instance ToExpr for Race.Error
deriving instance ToExpr for Diagnostic
deriving instance ToExpr for Outcome

private def accepted (n : World) (h : List Race.Event) :
    Option (Except Diagnostic (World × List Race.Event)) := some (.ok (n,h))
private def rejected (d : Diagnostic) : Option (Except Diagnostic (World × List Race.Event)) := some (.error d)

private structure ResultProof where
  world : Lean.Expr
  rank : Nat
  proof : Lean.Expr

private structure Cache where
  symbols : Symbols
  data : Std.HashMap Lean.Expr Lean.Expr := {}
  locals : Std.HashMap Lean.Expr Lean.Expr := {}
  invalid : Std.HashMap Lean.Expr Lean.Expr := {}
  nodes : Std.HashMap (Lean.Expr × Lean.Expr) ResultProof := {}
  leaves : Std.HashMap Lean.Expr Lean.Expr := {}

private structure Context where
  args : Array Lean.Expr
  post : Lean.Expr
  solve : Syntax
  cache : IO.Ref Cache

/-- Install each auxiliary theorem synchronously, with kernel checking enabled.
This avoids retaining a separate asynchronous environment for each proof node. -/
private def storeFact (args : Array Lean.Expr) (type value : Lean.Expr) : MetaM Lean.Expr := do
  let name ← mkAuxDeclName `certificate
  let type ← mkForallFVars args type
  let value ← mkLambdaFVars args value
  let decl := Declaration.thmDecl { name, levelParams := [], type, value }
  let env ← ofExceptKernelException ((← getEnv).addDeclCore
    (Core.getMaxHeartbeats (← getOptions)).toUSize decl (← readThe Core.Context).cancelTk? true)
  setEnv env
  return mkAppN (mkConst name) args

private def dataTerm (ctx : Context) (type value : Lean.Expr) : TacticM Lean.Expr := do
  let cache ← ctx.cache.get
  if let some term := cache.data[value]? then return term
  let term ← mkData ctx.args type (decodeLits (literals cache.symbols) value)
  ctx.cache.modify fun c => {c with data := c.data.insert value term}
  return term

private def worldTerm (ctx : Context) (w : World) : TacticM Lean.Expr := do
  let base ← dataTerm ctx (mkConst ``World) (toExpr (shared w))
  let kt := mkConst ``ThreadId
  let tt := mkConst ``Thread
  let pair := mkConst ``Prod.mk [.zero,.zero]
  let entries ← w.threads.mapM fun (k,t) => do
    return mkApp4 pair kt tt (toExpr k) (← dataTerm ctx tt (toExpr t))
  return mkApp2 (mkConst ``frameWorld) base
    (← mkListLit (mkApp2 (mkConst ``Prod [.zero,.zero]) kt tt) entries)

private def leaf (ctx : Context) (o : Outcome) : TacticM Lean.Expr := do
  let cache ← ctx.cache.get
  let oe := decodeLits (literals cache.symbols) (toExpr o)
  if let some pr := cache.leaves[oe]? then return pr
  let type := mkApp ctx.post oe
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← getGoals
  setGoals [goal.mvarId!]
  evalTactic ctx.solve
  unless (← getGoals).isEmpty do throwError "unproved terminal outcome: {type}"
  setGoals rest
  let pr ← storeFact ctx.args type (← instantiateMVars goal)
  ctx.cache.modify fun c => {c with leaves := c.leaves.insert oe pr}
  return pr

/-- Only the selected arithmetic redex receives a symbolic integer name.
The full world's thread order and its other threads are preserved. -/
private def nextWorld (ctx : Context) (w : World) (k : ThreadId) (t : Thread) (n : World) : TacticM World := do
  let syms := (← ctx.cache.get).symbols
  if syms.values.isEmpty then return n
  let .eval (.binOp _ (.val (.lit (.int _))) (.val (.lit (.int _)))) := t.control | return n
  let (patch,syms) := symbolicAdvance syms (shared w) k t
  ctx.cache.modify fun c => {c with symbols := syms}
  let some u := patch.bind (fun p => p.threads.lookup k) | throwError "missing arithmetic successor"
  return {n with threads := n.threads.map fun (id,th) => (id, if id = k then u else th)}

private def someValue (type v : Lean.Expr) := mkApp2 (mkConst ``Option.some [.zero]) type v

/-- Share the reduction of a selected thread across arbitrary other thread tables.
Spawning also tests global thread freshness and is checked in the actual table. -/
private def localFacts (ctx : Context) (w : Lean.Expr) (k : ThreadId) (t : Thread)
    (active : Lean.Expr) (n : Option (World × Lean.Expr)) : TacticM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ke := toExpr k
  let tt := mkConst ``Thread
  let wt := mkConst ``World
  let base := w.appFn!.appArg!
  let ts := w.appArg!
  let te ← dataTerm ctx tt (toExpr t)
  let found ← mkEqRefl (someValue tt te)
  let invalidTerm := mkApp2 (mkConst ``invalidLocal) base te
  let nv := toExpr (none : Option (Loc × Race.Kind))
  let validLocal ← match (← ctx.cache.get).invalid[invalidTerm]? with
    | some pr => pure pr
    | none => do
      let pr ← storeFact ctx.args (← mkEq invalidTerm nv) (← mkEqRefl nv)
      ctx.cache.modify fun c => {c with invalid := c.invalid.insert invalidTerm pr}
      pure pr
  let valid := mkAppN (mkConst ``invalidAt) #[w,ke,te,found,validLocal]
  let target := n.map (fun p => someValue wt p.2) |>.getD (toExpr (none : Option World))
  let key := mkApp3 (mkConst ``advance) base ke te
  let spawn := match t.control with | .eval (.spawn _) => true | _ => false
  let advancePr ← if spawn then mkEqRefl target else do
    let forallPr ← match (← ctx.cache.get).locals[key]? with
      | some pr => pure pr
      | none => do
        let pr ← withLocalDeclD `others (← inferType ts) fun others => do
          let world := mkApp2 (mkConst ``frameWorld) base others
          let actual := mkApp3 (mkConst ``advance) world ke te
          let expected ← match n with
            | none => pure target
            | some (next,we) => do
              let some u := next.threads.lookup k | throwError "selected thread disappeared"
              let ue ← dataTerm ctx tt (toExpr u)
              let updated ← mkAppM ``FMap.insert #[others,ke,ue]
              pure (someValue wt (mkApp2 (mkConst ``frameWorld) we.appFn!.appArg! updated))
          let ty ← mkForallFVars #[others] (← mkEq actual expected)
          let pr ← mkLambdaFVars #[others] (← mkEqRefl expected)
          storeFact ctx.args ty pr
        ctx.cache.modify fun c => {c with locals := c.locals.insert key pr}
        pure pr
    pure (mkApp forallPr ts)
  let stepPr := mkAppN (mkConst ``stepAt) #[w,ke,te,target,active,found,advancePr]
  let flag := mkAppN (mkConst ``testAt) #[w,ke,target,valid,stepPr]
  return (valid,found,stepPr,flag)

private structure Edge where
  thread : ThreadId
  rank : Nat
  build : Nat → TacticM Lean.Expr

private def leProof (lo hi : Nat) : Lean.Expr :=
  mkApp2 (mkConst ``Nat.le_add_right) (toExpr lo) (toExpr (hi - lo))

private partial def exploreOutcomes (ctx : Context) (w : World) (mode : Option (List Race.Event))
    (path : Std.HashSet (Lean.Expr × Lean.Expr)) : TacticM ResultProof := do
  let we ← worldTerm ctx w
  let me := toExpr mode
  let key := (we,me)
  if let some done := (← ctx.cache.get).nodes[key]? then return done
  if path.contains key then throwError "reachable scheduling cycle; no uniform termination bound"
  let path := path.insert key
  let active ← mkEqRefl (toExpr (none : Option Exceptions.Completion))
  let mut rank := 0
  let mut pr := mkConst ``True.intro
  if let some c := mainResult w then
    let out := match c with | .returned v => Outcome.returned v | .raised x => Outcome.raised x
    let ce := decodeLits (literals (← ctx.cache.get).symbols) (toExpr c)
    pr := mkAppN (mkConst ``finished) #[ctx.post,we,me,ce,← mkEqRefl (← mkAppM ``some #[ce]),← leaf ctx out]
  else
    let mut flags : Std.HashMap Nat Lean.Expr := {}
    match enabled w with
    | [] =>
      unless blockedOnly w do throwError "unexpected stuck world"
      rank := 1
      pr := mkAppN (mkConst ``endBlocked) #[ctx.post,we,me,active,← mkEqRefl (toExpr ([] : List ThreadId)),
        ← mkEqRefl (toExpr true),← leaf ctx .deadlock]
    | first :: rest =>
      let mut edges : Array Edge := #[]
      for k in first :: rest do
        let ke := toExpr k
        let some t := w.threads.lookup k | throwError "unknown thread"
        let edge : Edge ← match mode with
          | none => do
            let some n := step k w | throwError "enabled invalid access"
            let next ← nextWorld ctx w k t n
            let child ← exploreOutcomes ctx next none path
            let te ← dataTerm ctx (mkConst ``Thread) (toExpr t)
            let (valid,found,stepPr,flag) ← localFacts ctx we k t active (some (next,child.world))
            flags := flags.insert k.id flag
            pure ⟨k,child.rank,fun bound => do
              return mkAppN (mkConst ``rawChoice) #[ctx.post,toExpr bound,toExpr child.rank,we,child.world,ke,te,
                active,valid,found,stepPr,child.proof,leProof child.rank bound]⟩
          | some h => do
            match checkedStep h k w with
            | none => throwError "enabled choice produced no transition"
            | some (.error d) =>
              let de := toExpr d
              let ok ← leaf ctx (diagnosticOutcome d)
              pure ⟨k,0,fun bound => do
                return mkAppN (mkConst ``errorChoice) #[ctx.post,toExpr bound,we,toExpr h,ke,de,
                  ← mkEqRefl (mkApp (mkConst ``rejected) de),ok]⟩
            | some (.ok (n,tr)) =>
              let child ← exploreOutcomes ctx (← nextWorld ctx w k t n) (some tr) path
              pure ⟨k,child.rank,fun bound => do
                return mkAppN (mkConst ``checkedChoice) #[ctx.post,toExpr bound,toExpr child.rank,we,child.world,
                  toExpr h,toExpr tr,ke,← mkEqRefl (mkApp2 (mkConst ``accepted) child.world (toExpr tr)),
                  child.proof,leProof child.rank bound]⟩
        edges := edges.push edge
      let bound := edges.foldl (fun n edge => max n edge.rank) 0
      let mut tail : List ThreadId := []
      let mut checks := mkConst ``True.intro
      for edge in edges.reverse do
        let ty := mkAppN (mkConst ``Choice) #[ctx.post,toExpr bound,we,me,toExpr edge.thread]
        let more := mkAppN (mkConst ``Choices) #[ctx.post,toExpr bound,we,me,toExpr tail]
        checks := mkApp4 (mkConst ``And.intro) ty more (← edge.build bound) checks
        tail := edge.thread :: tail
      rank := bound + 1
      let enabledPr ← if mode.isSome then mkEqRefl (toExpr (first :: rest)) else do
        let mut actual : List ThreadId := []
        let mut yes : List ThreadId := []
        let mut filterPr ← mkEqRefl (toExpr ([] : List ThreadId))
        for (k,t) in w.threads.reverse do
          let flag ← match flags[k.id]? with
            | some h => pure h
            | none => do
              let (_,_,_,h) ← localFacts ctx we k t active none
              pure h
          let on := flags.contains k.id
          let rule := if on then ``keepThread else ``skipThread
          filterPr := mkAppN (mkConst rule) #[we,toExpr k,toExpr actual,toExpr yes,flag,filterPr]
          actual := k :: actual
          if on then yes := k :: yes
        pure (mkAppN (mkConst ``enabledAt) #[we,toExpr actual,toExpr yes,active,← mkEqRefl (toExpr actual),filterPr])
      pr := mkAppN (mkConst ``allChoices) #[ctx.post,toExpr bound,we,me,toExpr first,toExpr rest,active,
        enabledPr,checks]
  let fact ← storeFact ctx.args (mkAppN (mkConst ``Certified) #[ctx.post,toExpr rank,we,me]) pr
  let result := {world := we,rank,proof := fact}
  ctx.cache.modify fun c => {c with nodes := c.nodes.insert key result}
  if (← ctx.cache.get).nodes.size % 128 == 0 then
    Lean.Meta.resetCache
  return result

/-- Check every enabled choice, memoizing worlds. A supplied race-freedom
proof permits sharing suffixes across different event histories. -/
private def certifyOutcomes (safe : Option Syntax) (solve : Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let_expr Outcomes e post := target | throwError "expected an Outcomes goal"
  let (args,syms,program) ← inputs e
  let cache ← IO.mkRef ({symbols := syms} : Cache)
  let (mode,compat) ← match safe with
    | some s => do
      let h ← elabTerm s (some (mkApp2 (mkConst ``Examples.RaceFree) e (mkConst ``Exceptions.Examples.initial)))
      pure (none,h)
    | none => pure (some ([] : List Race.Event),← mkEqRefl (toExpr ([] : List Race.Event)))
  let result ← exploreOutcomes ⟨args,post,solve,cache⟩ (start program Exceptions.Examples.initial) mode {}
  let proof := mkAppN (mkConst ``startContract) #[e,post,toExpr result.rank,toExpr mode,
    ← mkEqRefl (toExpr ([] : List String)),compat,result.proof]
  goal.assign proof
  replaceMainGoal []

elab "certify_outcomes" " using " h:term " with " solve:tacticSeq : tactic =>
  certifyOutcomes (some h.raw) solve.raw

elab "certify_outcomes" " with " solve:tacticSeq : tactic =>
  certifyOutcomes none solve.raw

end Cjr.Concurrent.Verification

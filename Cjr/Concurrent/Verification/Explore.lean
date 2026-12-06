import Cjr.Concurrent.Verification.Symbolic
import Cjr.Concurrent.Verification.Region

namespace Cjr.Concurrent.Verification
open Lean Lean.Meta Lean.Elab.Tactic Symbolic

private instance : Inhabited Thread := ⟨{control := .complete (.returned (.lit .unit))}⟩
private instance : Inhabited Region := ⟨⟨{state := stateInit}, [], []⟩⟩
private def orderKey (x y : Nat × Nat) : Ordering :=
  (compare x.1 y.1).then (compare x.2 y.2)

private structure Search where
  symbols : Symbols := {}
  controls : Array Thread := #[]
  controlIds : Std.HashMap Lean.Expr Nat := {}
  regions : Array Region := #[]
  regionIds : Std.HashMap (Lean.Expr × Lean.Expr) Nat := {}
  pending : Std.TreeSet (Nat × Nat) orderKey := {}

private abbrev SearchM := StateT Search (Except String)

private def label (t : Thread) : SearchM Nat := do
  let key := toExpr t
  if let some i := (← get).controlIds[key]? then return i
  let i := (← get).controls.size
  modify fun s => {s with controls := s.controls.push t, controlIds := s.controlIds.insert key i}
  return i

private def ensureRegion (w : World) (h : List Race.Event) (entries : Labels) : SearchM Nat := do
  let key := (toExpr w, toExpr h)
  let s ← get
  if let some i := s.regionIds[key]? then
    let r := s.regions[i]!
    let added := entries.filter (!r.allowed.contains ·)
    unless added.isEmpty do
      let r := {r with allowed := added ++ r.allowed}
      set {s with regions := s.regions.set! i r, pending := s.pending.insert (h.length,i)}
    return i
  let i := s.regions.size
  set {s with
    regions := s.regions.push ⟨w,h,entries⟩
    regionIds := s.regionIds.insert key i
    pending := s.pending.insert (h.length,i)}
  return i

private def traceAfter (r : Region) (k : ThreadId) (t : Thread) : List Race.Event :=
  match eventFor r.base k t r.history.length with
  | none => r.history
  | some e => e :: r.history

/-- Close each region under every local control and propagate all untouched
threads to successor regions. This may include extra combinations of controls. -/
private partial def saturate : SearchM Unit := do
  let s ← get
  let some atKey := s.pending.min? | return ()
  let i := atKey.2
  set {s with pending := s.pending.erase atKey}
  let r := s.regions[i]!
  for (k,j) in r.allowed do
    let t := s.controls[j]!
    if let some _ := invalidLocal r.base t then throw "invalid raw access"
    let (next, syms) := symbolicAdvance (← get).symbols r.base k t
    modify fun g => {g with symbols := syms}
    if let some patch := next then
      let tr := traceAfter r k t
      let writes ← patch.threads.mapM fun (who,u) => do return (who, ← label u)
      let keys := writes.map Prod.fst
      let _ ← ensureRegion (shared patch) tr (writes ++ r.allowed.filter (!keys.contains ·.1))
  saturate

private def search (symbols : Symbols) (e : Cjr.Expr) : Except String Search := Prod.snd <$> (do
  let w := start e Exceptions.Examples.initial
  let i ← label {control := .eval e}
  let _ ← ensureRegion (shared w) [] [(⟨0⟩, i)]
  saturate : SearchM Unit).run {symbols}

private def fallbackThread : Thread := {control := .complete (.returned (.lit .unit))}
def threadPool (xs : List Thread) : Pool := fun i => xs[i]?.getD fallbackThread

private def conj (p q : Lean.Expr) : MetaM Lean.Expr :=
  return mkApp4 (mkConst ``And.intro) (← inferType p) (← inferType q) p q

private structure Facts where
  args : Array Lean.Expr
  search : Search
  pool : Lean.Expr
  regions : Array Lean.Expr

private partial def certify (ctx : Facts) (i : Nat)
    (known : IO.Ref (Std.HashMap Nat Lean.Expr)) (active : List Nat) : MetaM Lean.Expr := do
  if let some proof := (← known.get)[i]? then return proof
  if active.contains i then throwError "cyclic transition between distinct regions"
  let r := ctx.search.regions[i]!
  let src := ctx.regions[i]!
  let mut checks := mkConst ``True.intro
  let valid ← mkEqRefl (toExpr (none : Option (Loc × Race.Kind)))
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let mut count := r.allowed.length
  for (k,j) in r.allowed.reverse do
    count := count - 1
    let t := ctx.search.controls[j]!
    let mut proof := mkConst ``True.intro
    if let some patch := (symbolicAdvance ctx.search.symbols r.base k t).1 then
      let tr := traceAfter r k t
      let dstId := ctx.search.regionIds[(toExpr (shared patch), toExpr tr)]!
      let dst := ctx.regions[dstId]!
      let writes := patch.threads.map fun (who,u) => (who,ctx.search.controlIds[toExpr u]!)
      let ws := toExpr writes
      let base := mkApp (mkConst ``Region.base) dst
      let p := mkApp3 (mkConst ``rebuild) base ctx.pool ws
      let h := mkApp (mkConst ``Region.history) dst
      if dstId == i then
        let m := mkAppN (mkConst ``Move.within) #[ctx.pool, src, ws, ← mkEqRefl base, yes]
        proof := mkAppN (mkConst ``Continue.stay) #[ctx.pool,src,p,h,ws,m]
      else
        let m := mkAppN (mkConst ``Move.mk) #[ctx.pool, src, p, h, dst, ws,
          ← mkEqRefl base, ← mkEqRefl h, ← mkEqRefl (mkApp2 (mkConst ``decode) ctx.pool ws), yes, yes]
        let child ← certify ctx dstId known (i :: active)
        proof := mkAppN (mkConst ``Continue.leave) #[ctx.pool,src,p,h,dst,ws,child,m]
      if let some ev := eventFor r.base k t r.history.length then
        let hist := mkApp (mkConst ``Region.history) src
        let event := toExpr ev
        let clear ← if ev.accesses.isEmpty then
          pure (mkApp3 (mkConst ``clear_empty) hist event (← mkEqRefl (toExpr ([] : List Race.Access))))
        else do
          unless orderedAccesses r.history ev do throwError "unordered access at {reprStr ev}"
          pure (mkApp3 (mkConst ``clear_of_ordered) hist event yes)
        proof ← conj clear proof
    let base := mkApp (mkConst ``Region.base) src
    let hist := mkApp (mkConst ``Region.history) src
    let localType := mkAppN (mkConst ``CheckAt) #[base,hist,toExpr k,mkApp ctx.pool (toExpr j),
      mkApp2 (mkConst ``Continue) ctx.pool src]
    let tail := toExpr (r.allowed.drop (count + 1))
    let tailType := mkApp3 (mkConst ``LocalChecks) ctx.pool src tail
    checks := mkApp4 (mkConst ``And.intro) localType tailType (← conj valid proof) checks
  let result ← mkFact ctx.args (mkApp2 (mkConst ``Region.Safe) ctx.pool src)
    (mkApp3 (mkConst ``region_safe) ctx.pool src checks)
  known.modify (·.insert i result)
  return result


/-- Explore an overapproximation, then submit its inductive invariant and
every local preservation obligation to Lean's kernel. -/
elab "check_schedules " program:term : tactic => do
  let e ← elabTerm program (some (mkConst ``Cjr.Expr))
  let (args,symbols,value) ← inputs e
  let graph ← match search symbols value with
    | .ok result => pure result
    | .error reason => throwError "could not construct execution regions: {reason}"
  let lits := literals graph.symbols
  let ts ← graph.controls.mapM fun t => mkData args (mkConst ``Thread) (decodeLits lits (toExpr t))
  let pool ← mkData args (mkConst ``Pool) (mkApp (mkConst ``threadPool) (← mkListLit (mkConst ``Thread) ts.toList))
  let regs ← graph.regions.mapM fun r =>
    mkData args (mkConst ``Region) (mkApp3 (mkConst ``Region.mk) (decodeLits lits (toExpr r.base)) (toExpr r.history) (toExpr r.allowed))
  let cache ← IO.mkRef {}
  let safe ← certify ⟨args,graph,pool,regs⟩ 0 cache []
  let r := regs[0]!
  let initial := mkConst ``Exceptions.Examples.initial
  let result := mkAppN (mkConst ``certifyStart) #[pool,r,e,initial,safe,
    ← mkEqRefl (mkApp (mkConst ``Region.base) r), ← mkEqRefl (toExpr ([] : List Race.Event)),
    ← mkEqRefl (mkApp pool (toExpr (0 : Nat))), ← mkEqRefl (toExpr true)]
  (← getMainGoal).assign result
  replaceMainGoal []

end Cjr.Concurrent.Verification

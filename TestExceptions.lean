import Cjr.Exceptions.Examples
import Cjr.Examples
import Lean.Data.Json
open Lean
open Cjr
open Cjr.Exceptions.Examples

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError ("Exception acceptance failed: " ++ name))
private def rejects (name : String) (p : Cangjie.Prog) : IO Unit :=
  check name (match Cangjie.emit p with | .error _ => true | .ok _ => false)

private def contexts : List CtxItem :=
  [.letCtx (some "x") unit, .varBindCtx "x" unit, .popCtx ⟨0⟩,
   .assignCtx "x", .stackLoadCtx, .stackAssignL unit, .stackAssignR (.lit .unit),
   .stackFieldL 0 unit, .stackFieldR (.lit .unit) 0, .appL unit, .appR (.lit .unit),
   .ifCtx unit unit, .seqCtx unit, .binOpL .plus unit, .binOpR .plus (.lit (.int 0)),
   .allocCtx, .freeCtx, .loadCtx, .storeL unit, .storeR (.lit .unit),
   .offsetL unit, .offsetR (.lit .unit), .structCtx [] [], .structLoadCtx 0,
   .structStoreCtx "x" 0, .newCtx [] [], .fieldLoadCtx 0,
   .fieldStoreL 0 unit, .fieldStoreR (.lit .unit) 0]

def main (args : List String) : IO Unit := do
  let outDir := args.headD ".lake/exception-output"
  IO.FS.createDirAll outDir
  for e in [Expr.app Cjr.Examples.factorial (int 5), Cjr.Examples.counter,
      Cjr.Examples.rawRoundTrip, Cjr.Examples.objectRoundTrip, Cjr.Examples.structRoundTrip,
      Cjr.Examples.order] do
    check "legacy evaluator agreement including final heaps" (match Cjr.run 2000 e stateInit,
        Exceptions.run 20000 e stateInit with
      | .done v s, .done w t => v == w && reprStr s == reprStr t
      | _, _ => false)
  let mut manifest : List Lean.Json := []
  for (name, body, expected) in programs do
    check name (returns body expected)
    let source ← match Cangjie.emit (sourceProgram body) with
      | .ok s => pure s
      | .error errors => throw (IO.userError s!"{name}: {errors}")
    IO.FS.writeFile (outDir ++ "/" ++ name ++ ".cj") source
    manifest := manifest ++ [Lean.Json.mkObj [("name", toJson name), ("expected", toJson expected)]]
  IO.FS.writeFile (outDir ++ "/manifest.json") (Lean.Json.compress (toJson manifest))
  for k in contexts do
    let result := Exceptions.run 2000 (fillItem k throwFirst) initial
    check "exception propagation through every ordinary context" (match result with
      | .raised exn s => s.exceptions.lookup exn == some "FirstException" && s.stack.isEmpty
      | _ => false)
  let uncaught := .varBind "count" (int 0)
    (.tryE (.varBind "local" (int 1) throwFirst) [] (some (digit 4)))
  check "unhandled exception runs cleanup and removes both slots" (match Exceptions.run 2000 uncaught initial with
    | .raised _ s => s.stack.isEmpty && s.next == 2
    | _ => false)
  check "finally executes once on propagation" (match Exceptions.run 2000
      (.tryE throwFirst [] (some (.exceptionNew "SecondException"))) initial with
    | .raised exn s => exn == ⟨0⟩ && s.nextException == 2
    | _ => false)
  let framed := {initial with stack := initial.stack.insert ⟨20⟩ (.lit (.int 9)), next := 21}
  check "unwinding preserves unrelated stack bindings" (match Exceptions.run 2000 localCleanup framed with
    | .done (.lit (.int 7)) s => s.stack.lookup ⟨20⟩ == some (.lit (.int 9)) &&
        (s.stack.lookup ⟨21⟩).isNone && s.next == 22
    | _ => false)
  for term in [Expr.throwE (int 1), .throwE (.val (.lit (.exception ⟨9⟩))),
      .exceptionNew "Missing", .tryE (int 1) [] none,
      .tryE unit [.handler ["Missing"] none unit] none, .load (.val (.lit .null))] do
    check "invalid expressions remain stuck, never catchable" (match Exceptions.run 2000 term initial with
      | .stuck _ => true | _ => false)
  check "fuel exhaustion is distinct" (match Exceptions.run 3 (.whileE (.val (.lit (.bool true))) unit) initial with
    | .timeout _ => true | _ => false)
  for ds in [[ExceptionDecl.mk "A" "A"], [⟨"A", "B"⟩, ⟨"B", "A"⟩],
      [⟨"A", "Missing"⟩], [⟨"A", "Exception"⟩, ⟨"A", "Exception"⟩], [⟨"Error", "Exception"⟩]] do
    check "invalid runtime hierarchy" (match Exceptions.run 10 unit {initial with exceptionTypes := ds} with
      | .invalidDeclarations => true | _ => false)
    rejects "invalid emitted hierarchy" {exceptionTypes := ds}
  rejects "undeclared constructor" {main := .exceptionNew "Missing"}
  rejects "Error constructor" {main := .exceptionNew "Error"}
  rejects "unknown catch type" {main := .tryE unit [.handler ["Missing"] none unit] none}
  rejects "Error catch" {main := .tryE unit [.handler ["Error"] none unit] none}
  rejects "missing handler and finally" {main := .tryE unit [] none}
  rejects "invalid binder" {main := .tryE unit [.handler [] (some "a-b") unit] none}
  rejects "runtime exception reference" {main := .val (.lit (.exception ⟨0⟩))}
  rejects "invalid literal throw" {main := .throwE (int 1)}
  rejects "Error signature" {fns := [{name := "bad", arg := some "x", tys := ["Error"], body := .throwE (.var "x"), ret := "Nothing"}]}
  rejects "layout/exception collision" {classes := [⟨"FirstException", []⟩], exceptionTypes := declarations}
  rejects "reserved exception root" {classes := [⟨"Exception", []⟩]}
  rejects "unknown exception inside closure value" {main := .val (.recE none none (.exceptionNew "Missing"))}
  let shadow : Expr := .tryE (.throwE (.var "outer"))
    [.handler [] (some "e") (.throwE (.var "e"))] (some (.var "e"))
  check "substitution respects catch binding and finally scope"
    (subst "e" (.lit (.int 99)) shadow == .tryE (.throwE (.var "outer"))
      [.handler [] (some "e") (.throwE (.var "e"))] (some (int 99)))
  let renamed := Cangjie.renamePtr 4 "p" (.tryE (.throwE (.val (.lit (.ptr 4))))
    [.handler [] none (.load (.val (.lit (.ptr 4))))] (some (.free (.val (.lit (.ptr 4))))))
  check "pointer restoration traverses all exception branches"
    (renamed == .tryE (.throwE (.var "p")) [.handler [] none (.load (.var "p"))] (some (.free (.var "p"))))
  IO.println s!"Exception checks passed: {programs.length} emitted programs, {contexts.length} evaluation contexts, cleanup, identity, hierarchy rejection, substitution, and stuck/timeout distinction."

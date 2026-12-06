import Cjr.Concurrent.Examples
import Cjr.Exceptions.Examples
import Cjr.Examples
import Lean.Data.Json
open Cjr
open Lean (Json toJson)
open Cjr.Concurrent
open Cjr.Concurrent.Examples
open Cjr.Exceptions.Examples (int unit first initial declarations)

-- A supplied race-freedom proof must be reused in the generated certificate.
open Lean in
run_meta do
  let proof ← getConstInfo ``recovery_outcomes
  unless proof.value?.any (fun body => (body.find? (·.isConstOf ``sharedRecovery_raceFree_forall)).isSome) do
    throwError "the outcome checker discarded the supplied race-freedom proof"

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError ("Thread acceptance failed: " ++ name))
private def rejects (name : String) (e : Expr) : IO Unit :=
  check name (match Cangjie.emit (sourceProgram e) with | .error _ => true | _ => false)

private def deadlocked : World :=
  {state := initial, nextThread := 3,
   threads := [(⟨0⟩,{control := .eval (.get (.val (.lit (.future ⟨1⟩)))), status := .waiting ⟨1⟩}),
     (⟨1⟩,{control := .eval (.get (.val (.lit (.future ⟨2⟩)))), status := .waiting ⟨2⟩}),
     (⟨2⟩,{control := .eval (.get (.val (.lit (.future ⟨1⟩)))), status := .waiting ⟨1⟩})],
   futures := [(⟨1⟩,⟨⟨1⟩,none⟩),(⟨2⟩,⟨⟨2⟩,none⟩)]}

private def driveMain : Nat → World → World
  | 0, w => w
  | n+1, w => match Concurrent.step ⟨0⟩ w with
    | none => w
    | some next => driveMain n next

private def tuple (ns : List Int) : Val := .struct (ns.map (fun n => .lit (.int n)))

private def checkLitmus : IO Unit := do
  for scheduler in [mainFirst, roundRobin] do
    check "atomic tickets are distinct and the counter reaches two"
      (match runWith scheduler 2000 Tickets.atomic initial with
       | .done v _ => v == tuple [0, 1, 2] || v == tuple [1, 0, 2]
       | _ => false)
    check "parallel sum after both joins" (returns scheduler ParallelSum.joined 10)
    check "ordered transfers return both final balances"
      (match runWith scheduler 2000 Transfer.ordered initial with
       | .done v _ => v == tuple [8, 12]
       | _ => false)
  let duplicate ← IO.ofExcept Witnesses.duplicateTickets
  check "split lock gives two zero tickets and a counter of one"
    (match duplicate with | .done v _ => v == tuple [0, 0, 1] | _ => false)
  let early ← IO.ofExcept Witnesses.unjoinedRead
  check "unjoined read races with the right worker's completed write"
    (match early with
     | .diagnostic (.raceError err) w =>
       let cell := Race.Cell.object ⟨0⟩ 1
       decide (err.first = ⟨cell, .write⟩ ∧ err.second = ⟨cell, .read⟩ ∧
         err.prior.thread = ⟨2⟩ ∧ err.attempted.thread = ⟨0⟩) &&
         w.state.obj.lookup (⟨0⟩, 1) == some (.lit (.int 7))
     | _ => false)
  let cycle ← IO.ofExcept Witnesses.oppositeLocks
  check "opposite transfers deadlock with each worker waiting for its peer's lock"
    (match cycle with
     | .deadlock w =>
       (w.threads.lookup ⟨0⟩).any (fun t => t.status == .waiting ⟨1⟩) &&
       (w.threads.lookup ⟨1⟩).any (fun t => t.status == .waitingMutex ⟨1⟩) &&
       (w.threads.lookup ⟨2⟩).any (fun t => t.status == .waitingMutex ⟨0⟩) &&
       w.mutexes.lookup ⟨0⟩ == some (.held ⟨1⟩ 0) &&
       w.mutexes.lookup ⟨1⟩ == some (.held ⟨2⟩ 0)
     | _ => false)
  IO.println "Concurrency litmus checks passed: tickets, parallel sum, transfers, and all three witness schedules."

def main (args : List String) : IO Unit := do
  checkLitmus
  let outDir := args.headD ".lake/thread-output"
  IO.FS.createDirAll outDir
  let mut manifest : List Json := []
  for (name, body, expected, failures) in programs ++ mutexPrograms do
    check (name ++ " round robin") (returns roundRobin body expected)
    check (name ++ " main first") (returns mainFirst body expected)
    check (name ++ " failure publication count") (match Concurrent.run 10000 body initial with
      | .done _ w => w.failures.length == failures
      | _ => false)
    let source ← match Cangjie.emit (sourceProgram body) with
      | .ok source => pure source
      | .error errors => throw (IO.userError s!"{name}: {errors}")
    IO.FS.writeFile (outDir ++ "/" ++ name ++ ".cj") source
    manifest := manifest ++ [Json.mkObj [("name",toJson name),("expected",toJson expected),
      ("failures",toJson failures),("outcome",toJson "done")]]
  for c in Emission.cases do
    let mut observed := []
    for scheduler in [roundRobin, mainFirst] do
      match runWith scheduler 10000 c.body initial with
      | .done (.lit (.int n)) w =>
        check (c.name ++ " result") (c.permitted.contains n && w.failures.isEmpty)
        observed := n :: observed
      | outcome => throw (IO.userError s!"{c.name}: {repr outcome}")
    check (c.name ++ " permitted schedules exercised") (c.permitted.all observed.contains)
    let source ← match Cangjie.emit c.program with
      | .ok source => pure source
      | .error errors => throw (IO.userError s!"{c.name}: {errors}")
    IO.FS.writeFile (outDir ++ "/" ++ c.name ++ ".cj") source
    manifest := manifest ++ [Json.mkObj [("name",toJson c.name),("permitted",toJson c.permitted),
      ("failures",toJson (0 : Nat)),("outcome",toJson "done")]]
  for (name, term) in [
      ("get on a mutex alias", Expr.letE (some "m") .mutexNew (.get (.var "m"))),
      ("lock on a future", Expr.lockE (.spawn (int 1)) none),
      ("throwing a mutex", Expr.throwE .mutexNew)] do
    rejects name term
  for p in [({classes := [⟨"Holder", [("f", "Future<Error>")]⟩]} : Cangjie.Prog),
      {classes := [⟨"Mutex", []⟩]}, {exceptionTypes := [⟨"Future", "Exception"⟩]},
      {fns := [{name := "wrongArity", body := unit, ret := "Future<Future<Int64, Bool>>"}]},
      {fns := [{name := "badFuture", body := unit, ret := "Future<>"}]}] do
    check "invalid concurrency metadata rejected" (Cangjie.emit p).isOk.not
  for scheduler in [roundRobin, mainFirst] do
    check "shared recovery publishes the original exception after cleanup"
      (match runWith scheduler 1000 sharedRecovery initial with
       | .done (.lit (.int 42)) w =>
         match w.failures, w.futures.lookup ⟨1⟩ with
         | [(child, original)], some ⟨producer, some (.raised published)⟩ =>
           child == producer && original == published &&
           w.state.exceptions.lookup original == some "FirstException" &&
           w.mutexes.lookup ⟨0⟩ == some .unlocked && w.state.obj.lookup (⟨0⟩, 0) == some (.lit (.int 42))
         | _, _ => false
       | _ => false)
  let lockCycle := Expr.letE (some "m") .mutexNew
    (.lockE (.var "m") (some (.seq
      (.tryE (.lockE (.var "m") (some (.throwE first))) [.handler [] none unit] none)
      (.get (.spawn (.lockE (.var "m") none))))))
  check "inner unwind leaves the outer lock held across a competing future wait"
    (match Concurrent.run 500 lockCycle initial with
     | .deadlock w => w.mutexes.lookup ⟨0⟩ == some (.held ⟨0⟩ 0) &&
         (w.threads.lookup ⟨1⟩).any (fun t => t.status == .waitingMutex ⟨0⟩)
     | _ => false)
  for (_, body, _, _) in mutexPrograms do
    check "all mutex acquisitions released at exit" (match Concurrent.run 10000 body initial with
      | .done _ w => w.mutexes.all (fun (_, lock) => decide (lock = .unlocked))
      | _ => false)
  check "synchronization exception type imports std.sync even without a lock operation"
    (match Cangjie.emit (sourceProgram (.tryE (int 42) [.handler [Exceptions.illegalSynchronization] none (int 0)] none)) with
     | .ok source => source.startsWith "import std.sync"
     | _ => false)
  check "built-in synchronization exception is final"
    (!Exceptions.validDeclarations [⟨"Custom", Exceptions.illegalSynchronization⟩])
  rejects "runtime mutex cannot be emitted" (.val (.lit (.mutex ⟨0⟩)))
  let raisedProgram : Cangjie.Prog := {exceptionTypes := declarations, main := mainRaised}
  let raisedSource ← match Cangjie.emit raisedProgram with
    | .ok source => pure source | .error errors => throw (IO.userError s!"main raised: {errors}")
  IO.FS.writeFile (outDir ++ "/main_raised.cj") raisedSource
  manifest := manifest ++ [Json.mkObj [("name",toJson "main_raised"),("outcome",toJson "raised"),
    ("failures",toJson (1 : Nat))]]
  IO.FS.writeFile (outDir ++ "/manifest.json") (Json.compress (toJson manifest))
  for (name,e) in [("reject_capture",directCapture),("reject_transitive",transitiveCapture),
      ("reject_nested",nestedCapture)] do
    IO.FS.writeFile (outDir ++ "/" ++ name ++ ".cj") (Cangjie.printProgUsing true {} (sourceProgram e))
  for e in [directCapture, transitiveCapture, nestedCapture,
      Expr.varBind "x" (int 1) (.spawn (.assign "x" (int 2))),
      .varBind "x" (int 1) (.recE (some "self") none
        (.seq (.var "x") (.get (.spawn (.app (.var "self") unit)))))] do
    check "capture rejected before executing" (match Concurrent.run 1000 e initial with | .invalidCapture _ => true | _ => false)
    rejects "capture refused by checked emission" e
  let unsafeClosure : Expr := .spawn (.val (.recE none none (.stackLoad (.val (.lit (.stack 0))))))
  check "runtime backstop rejects substituted stack references" (!Captures.stackFree unsafeClosure)
  check "runtime capture guard is enforced by spawn"
    ((Concurrent.step ⟨0⟩ (Concurrent.start unsafeClosure initial)).isNone)
  let blocked := driveMain 50 (Concurrent.start basic initial)
  check "pending get suspends only its caller"
    ((blocked.threads.lookup ⟨0⟩).any (fun t => t.status == .waiting ⟨1⟩) &&
     (blocked.threads.lookup ⟨1⟩).any (fun t => t.status == .running) &&
     (Concurrent.step ⟨0⟩ blocked).isNone && (Concurrent.step ⟨1⟩ blocked).isSome)
  let foreignStack : World := {
    state := initial
    threads := [(⟨0⟩,{control := .eval (int 7), stack := [(⟨5⟩,.lit (.int 7))]}),
      (⟨1⟩,{control := .eval (.stackLoad (.val (.lit (.stack 5))))})]}
  check "a child cannot read another thread's stack slot"
    ((Concurrent.step ⟨1⟩ foreignStack).isNone)
  check "waiting cycle is deadlock, not stuck or timeout" (match runWorld roundRobin 100 ⟨0⟩ deadlocked with
    | .deadlock _ => true | _ => false)
  check "invalid handle is stuck" (match Concurrent.run 100 (.get (.val (.lit (.future ⟨9⟩)))) initial with
    | .stuck _ => true | _ => false)
  check "non-future operand is stuck" (match Concurrent.run 100 (.get (int 1)) initial with | .stuck _ => true | _ => false)
  check "live infinite child is timeout, not deadlock"
    (match Concurrent.run 100 (.get (.spawn (.whileE (.val (.lit (.bool true))) unit))) initial with
      | .timeout _ => true | _ => false)
  check "invalid scheduler is explicit"
    (match runWith (fun _ _ => ⟨99⟩) 100 basic initial with | .invalidSchedule _ _ => true | _ => false)
  check "main exit does not join child"
    (match runWith mainFirst 100 mainExit initial with
      | .done (.lit (.int 7)) w => (w.futures.lookup ⟨1⟩).any (fun f => f.result.isNone)
      | _ => false)
  check "main exception exits without joining child after its own unwinding"
    (match Concurrent.run 1000 mainRaised initial with
      | .raised exn w => w.state.exceptions.lookup exn == some "FirstException" &&
          (w.futures.lookup ⟨1⟩).any (fun f => f.result.isNone)
      | _ => false)
  check "failed child executes finally before publishing"
    (match Concurrent.run 1000 failedFinally initial with | .done _ w => w.state.nextException == 2 | _ => false)
  check "main exception runs its own finally before exiting"
    (match Concurrent.run 1000 (.tryE mainRaised [] (some (.new [] [int 1]))) initial with
      | .raised _ w => w.state.next == 1 && w.state.obj.lookup (⟨0⟩,0) == some (.lit (.int 1))
      | _ => false)
  rejects "runtime future literal cannot be emitted" (.val (.lit (.future ⟨1⟩)))
  rejects "literal get operand cannot be emitted" (.get (int 1))
  for e in [Expr.app Cjr.Examples.factorial (int 5), Cjr.Examples.counter,
      Cjr.Examples.rawRoundTrip, Cjr.Examples.objectRoundTrip, Cjr.Examples.structRoundTrip] do
    check "original sequential results preserved" (match Cjr.run 2000 e stateInit, Concurrent.run 20000 e stateInit with
      | .done v s, .done v' w => v == v' && reprStr s == reprStr w.state
      | _, _ => false)
  for (_,e,expected) in Cjr.Exceptions.Examples.programs do
    check "sequential exceptions preserved" (returns roundRobin e expected)
  IO.println s!"Thread checks passed: {programs.length + mutexPrograms.length + Emission.cases.length} programs under two schedulers, capture rejection, blocking, deadlock, failure identity, main exit, and sequential compatibility."

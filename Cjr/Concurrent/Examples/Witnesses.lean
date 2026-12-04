import Cjr.Concurrent.Examples.Tickets
import Cjr.Concurrent.Examples.ParallelSum
import Cjr.Concurrent.Examples.Transfer

namespace Cjr.Concurrent.Examples.Witnesses

/-- Run one chosen thread through its next specified event, retaining the
monitor's actual history for subsequent choices and the final runner. -/
private def untilAction (tid : ThreadId) (action : Race.Action) :
    Nat → World → List Race.Event → Except String (World × List Race.Event)
  | 0, _, _ => .error s!"thread {tid.id} did not reach {repr action} within the step bound"
  | fuel+1, w, history => do
    let some outcome := checkedStep history tid w
      | throw s!"thread {tid.id} blocked before {repr action}"
    let .ok (next, events) := outcome
      | throw s!"thread {tid.id} encountered a diagnostic before {repr action}"
    if let e :: _ := events then
      if e.id == history.length && e.action == action then return (next, events)
    untilAction tid action fuel next events

private def replay (e : Expr) (choices : List (Nat × Race.Action)) : Except String RunResult := do
  let initial := Exceptions.Examples.initial
  if !Exceptions.validDeclarations initial.exceptionTypes || !(Captures.check e).isEmpty then
    throw "witness program failed source validation"
  let mut w := start e initial
  let mut history := []
  let mut previous : ThreadId := ⟨0⟩
  for (tid, action) in choices do
    previous := ⟨tid⟩
    let (next, events) ← untilAction previous action 1000 w history
    w := next
    history := events
  return runTrace mainFirst 2000 previous w history

/-- Both workers finish their locked read before either writes. -/
def duplicateTickets := replay Tickets.splitLock
  [(0, .spawn ⟨2⟩), (1, .release ⟨0⟩), (2, .release ⟨0⟩)]

/-- The right worker has published its result, but main has yet to get it. -/
def unjoinedRead := replay ParallelSum.earlyRead
  [(0, .spawn ⟨2⟩), (2, .publish ⟨2⟩)]

/-- Each worker owns its source lock. Main then joins the first worker and
both workers wait for their destination locks. -/
def oppositeLocks := replay Transfer.sourceFirst
  [(0, .spawn ⟨2⟩), (1, .acquire ⟨0⟩), (2, .acquire ⟨1⟩)]

end Cjr.Concurrent.Examples.Witnesses

import Replay
import Controls
import Caption

namespace Cjr.Webview.Host
open Concurrent
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def blockedOnInput (s : RunState) (tid : ThreadId) : Bool :=
  (transition s.machine tid .idle).isNone &&
  (transition s.machine tid .close).isSome

def fixtureStart : RunState := ⟨initial Controls.program.main, [], []⟩
private def workerStarted (s : RunState) := s.machine.world.nextThread == 2
private def keepGoing (_ : RunState) := false

def forked := replay% fixtureStart workerStarted ⟨0⟩ Input.idle 1000
def waiting := replay% forked.state keepGoing ⟨1⟩ Input.idle 100
def ready := replay% waiting.state keepGoing ⟨0⟩ Input.idle 200
private def slider := replay% ready.state keepGoing ⟨1⟩ (Input.change 3 51) 1
private def handledSlider := replay% slider.state keepGoing ⟨1⟩ Input.idle 600
private def reset := replay% handledSlider.state keepGoing ⟨1⟩ (Input.click 2) 1
private def handledReset := replay% reset.state keepGoing ⟨1⟩ Input.idle 600
private def closing := replay% handledReset.state keepGoing ⟨1⟩ Input.close 1
private def published := replay% closing.state keepGoing ⟨1⟩ Input.idle 600
def joined := replay% published.state keepGoing ⟨0⟩ Input.idle 100

theorem fixture_execution : Prefix fixtureStart joined.state :=
  forked.reachable.trans <| waiting.reachable.trans <| ready.reachable.trans <|
  slider.reachable.trans <| handledSlider.reachable.trans <| reset.reachable.trans <|
  handledReset.reachable.trans <| closing.reachable.trans <| published.reachable.trans joined.reachable

def wasSet (s : RunState) (tid : ThreadId) (text : String) : Bool :=
  s.calls.any fun (t,op,args,_) =>
    t.id == tid.id && op == .setText && match args with
    | [.lit (.float 0), .lit (.int 1), .struct bytes] =>
      bytes.mapM (fun v => match v with | .lit (.int i) => some i | _ => none) ==
        some (text.toUTF8.data.toList.map fun b => (b.toNat : Int))
    | _ => false

private def received (s : RunState) (tid : ThreadId) (input : Input) : Bool :=
  s.calls.any fun (t,op,_,i) => t.id == tid.id && op == .nextEvent && decide (i = input)

def witnessOK : Bool :=
  forked.state.calls.any (fun (t,op,_,_) => t.id == 0 && op == .openView) &&
  received slider.state ⟨1⟩ (.change 3 51) && received reset.state ⟨1⟩ (.click 2) &&
  received closing.state ⟨1⟩ .close &&
  joined.state.calls.any (fun (t,op,_,_) => t.id == 0 && op == .closeView) &&
  blockedOnInput waiting.state ⟨1⟩ && !wasSet waiting.state ⟨0⟩ "Ready" &&
  blockedOnInput ready.state ⟨1⟩ && wasSet ready.state ⟨0⟩ "Ready" &&
  wasSet joined.state ⟨1⟩ "Level changed" && wasSet joined.state ⟨1⟩ "Reset" &&
  joined.state.history.any (fun e => match e.action with | .observe ⟨1⟩ => true | _ => false) &&
  (match mainResult joined.state.machine.world with | some (.returned (.lit .unit)) => true | _ => false) &&
  joined.state.machine.world.state.blocks.isEmpty && joined.state.machine.world.state.raw.isEmpty

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixture_observations : witnessOK = true := by decide +kernel

def accepted : List Race.Event → Bool
  | [] => true
  | e :: past => (verdict past e).isNone && accepted past

set_option maxRecDepth 100000 in
/-- The expanded fixture's entire witness passes both detector policies. -/
theorem fixture_history_accepted : accepted joined.state.history = true := by decide +kernel

private def readAddress (s : RunState) (tid : ThreadId) : Option Loc := do
  let e ← event s.machine tid s.history.length
  let [⟨.raw p,.read⟩] := e.accesses | none
  return p

-- Hold the main task at its first host read. Let the worker reach its own
-- copy, finish it, and free its buffer before the main task resumes.
private def mainCopy := replay% waiting.state (fun s => (readAddress s ⟨0⟩).isSome) ⟨0⟩ Input.idle 400
private def changeDuringCopy := replay% mainCopy.state keepGoing ⟨1⟩ (Input.change 3 70) 1
private def bothCopy := replay% changeDuringCopy.state (fun s => (readAddress s ⟨1⟩).isSome) ⟨1⟩ Input.idle 600
private def workerFreed := replay% bothCopy.state keepGoing ⟨1⟩ Input.idle 600

theorem overlapping_execution : Prefix fixtureStart workerFreed.state :=
  forked.reachable.trans <| waiting.reachable.trans <| mainCopy.reachable.trans <|
  changeDuringCopy.reachable.trans <| bothCopy.reachable.trans workerFreed.reachable

def overlappingCopies : Bool := Id.run do
  let some p := readAddress bothCopy.state ⟨0⟩ | return false
  let some q := readAddress bothCopy.state ⟨1⟩ | return false
  let a := bothCopy.state.machine.world.state
  let b := workerFreed.state.machine.world.state
  return p != q && a.blocks.lookup ⟨p⟩ == some (byteCount "Ready") &&
    a.blocks.lookup ⟨q⟩ == some (byteCount "Level changed") &&
    readAddress workerFreed.state ⟨0⟩ == some p &&
    b.blocks.lookup ⟨p⟩ == some (byteCount "Ready") && (b.raw.lookup ⟨p⟩).isSome &&
    (b.blocks.lookup ⟨q⟩).isNone && (b.raw.lookup ⟨q⟩).isNone

theorem overlapping_copy_observations : overlappingCopies = true := by decide +kernel

def badClient : Expr :=
  let p := Expr.var "p"
  let one := Expr.val (.lit (.int 1))
  .letE (some "p") (.alloc one)
    (.letE (some "f") (.spawn (fromUtf8 p one)) (.seq (.free p) (.get (.var "f"))))

private def badStart : RunState := ⟨initial badClient, [], []⟩
private def atFree (s : RunState) := match event s.machine ⟨0⟩ s.history.length with
    | some ⟨_,_,.freeRaw _,_⟩ => true | _ => false
private def badFork := replay% badStart workerStarted ⟨0⟩ Input.idle 40
private def badRead := replay% badFork.state keepGoing ⟨1⟩ Input.idle 100
private def preFree := replay% badRead.state atFree ⟨0⟩ Input.idle 30
def beforeFree := preFree.state

theorem badClient_prefix : Prefix ⟨initial badClient, [], []⟩ beforeFree :=
  badFork.reachable.trans <| badRead.reachable.trans preFree.reachable

def freeVerdict : Option Diagnostic := do
  let e ← event beforeFree.machine ⟨0⟩ beforeFree.history.length
  verdict beforeFree.history e

theorem unordered_borrow_free : ∃ err, freeVerdict = some (.raceError err) := by
  have h : (match freeVerdict with | some (.raceError _) => true | _ => false) = true := by decide +kernel
  cases he : freeVerdict <;> simp_all
  rename_i d; cases d <;> simp_all

/-- Pin the diagnostic to the worker's read and the parent's free on the
same concrete cell. The unmonitored machine also admits the free step. -/
def borrowConflict : Bool := (advanceWith beforeFree ⟨0⟩ .idle).isSome &&
  match freeVerdict with
  | some (.raceError err) =>
    err.prior.thread.id == 1 && err.attempted.thread.id == 0 &&
    decide (err.first = ⟨.raw 0,.read⟩) && decide (err.second = ⟨.raw 0,.deallocate⟩)
  | _ => false

theorem borrow_conflict_observed : borrowConflict = true := by decide +kernel

end Cjr.Webview.Host

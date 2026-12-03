import Cjr.Exceptions.Properties
import Cjr.Concurrent.Captures
import Cjr.Concurrent.Memory

namespace Cjr.Concurrent
open Exceptions (Control Completion Frame)

inductive Status where
  | running
  | waiting (future : FutureId)
  | waitingMutex (mutex : MutexId)
  | finished
  deriving Repr, BEq, DecidableEq

structure Thread where
  control : Control
  frames : List Frame := []
  stack : FMap StackId Val := []
  status : Status := .running
  deriving Repr

structure Future where
  thread : ThreadId
  result : Option Completion := none
  deriving Repr

structure World where
  state : State
  threads : FMap ThreadId Thread := []
  futures : FMap FutureId Future := []
  mutexes : FMap MutexId Mutex := []
  nextMutex : Nat := 0
  nextThread : Nat := 1
  failures : List (ThreadId × ExceptionId) := []
  deriving Repr

def start (e : Expr) (s : State := stateInit) : World :=
  {state := {s with stack := []}, threads := [(⟨0⟩, {control := .eval e, stack := s.stack})]}

def mainResult (w : World) : Option Completion := do
  let t ← w.threads.lookup ⟨0⟩
  match t.control, t.frames with
  | .complete result, [] => some result
  | _, _ => none

def loadThread (w : World) (t : Thread) : Exceptions.Config :=
  ⟨t.control, t.frames, {w.state with stack := t.stack}⟩

def putThread (w : World) (tid : ThreadId) (t : Thread) : World :=
  {w with threads := w.threads.insert tid t}

def localWorld (w : World) (tid : ThreadId) (t : Thread) (c : Exceptions.Config) : World :=
  {w with
    state := {c.state with stack := []}
    threads := w.threads.insert tid {t with control := c.control, frames := c.frames, stack := c.state.stack}}

def fresh (w : World) : Bool :=
  (w.threads.lookup ⟨w.nextThread⟩).isNone && (w.futures.lookup ⟨w.nextThread⟩).isNone

def spawnWorld (w : World) (tid : ThreadId) (t : Thread) (body : Expr) : World :=
  let child : ThreadId := ⟨w.nextThread⟩
  let future : FutureId := ⟨w.nextThread⟩
  {w with
    threads := (w.threads.insert tid {t with control := .complete (.returned (.lit (.future future)))})
      |>.insert child {control := .eval body}
    futures := w.futures.insert future ⟨child, none⟩
    nextThread := w.nextThread + 1}

def blockWorld (w : World) (tid : ThreadId) (t : Thread) (fid : FutureId) : World :=
  putThread w tid {t with status := .waiting fid}

def observeWorld (w : World) (tid : ThreadId) (t : Thread) (result : Completion) : World :=
  putThread w tid {t with control := .complete result, status := .running}

def publishWorld (w : World) (tid : ThreadId) (t : Thread) (result : Completion) : World :=
  {w with
    threads := w.threads.insert tid {t with status := .finished}
    futures := w.futures.insert ⟨tid.id⟩ ⟨tid, some result⟩
    failures := match result with
      | .returned _ => w.failures
      | .raised exn => w.failures ++ [(tid,exn)]}

def waitMutexWorld (w : World) (tid : ThreadId) (t : Thread) (mid : MutexId) : World :=
  putThread w tid {t with status := .waitingMutex mid}

def newMutexWorld (w : World) (tid : ThreadId) (t : Thread) : World :=
  let mid : MutexId := ⟨w.nextMutex⟩
  {observeWorld w tid t (.returned (.lit (.mutex mid))) with
    nextMutex := w.nextMutex + 1, mutexes := w.mutexes.insert mid .unlocked}

/-- Register a single unlock on the existing unwind stack only after acquiring. -/
def acquiredThread (t : Thread) (mid : MutexId) : Option Expr → Thread
  | none => {t with control := .complete (.returned (.lit .unit))}
  | some body => {t with
      control := .eval body
      frames := .ensure (some (.unlockE (.val (.lit (.mutex mid))))) :: t.frames}

def acquireWorld (w : World) (tid : ThreadId) (t : Thread) (mid : MutexId)
    (body : Option Expr) (held : Mutex) : World :=
  {putThread w tid (acquiredThread t mid body) with mutexes := w.mutexes.insert mid held}

def releaseWorld (w : World) (tid : ThreadId) (t : Thread) (mid : MutexId) (next : Mutex) : World :=
  {observeWorld w tid t (.returned (.lit .unit)) with mutexes := w.mutexes.insert mid next}

/-- Use the ordinary exception machine to allocate and throw a fresh typed exception. -/
def illegalUnlockWorld (w : World) (tid : ThreadId) (t : Thread) : World :=
  putThread w tid {t with control := .eval (.throwE (.exceptionNew Exceptions.illegalSynchronization))}

/-- A selected thread advances one machine or concurrency transition. Waiting
threads retain their continuation and cannot consume a pending result. -/
def advance (w : World) (tid : ThreadId) (t : Thread) : Option World :=
  match t.status with
  | .finished => none
  | .waitingMutex mid => match w.mutexes.lookup mid with
    | some .unlocked => some (putThread w tid {t with status := .running})
    | _ => none
  | .waiting fid => match w.futures.lookup fid with
    | some ⟨_,some result⟩ => some (observeWorld w tid t result)
    | _ => none
  | .running => match t.control, t.frames with
    | .eval .mutexNew, _ =>
      if (w.mutexes.lookup ⟨w.nextMutex⟩).isNone then some (newMutexWorld w tid t) else none
    | .eval (.lockE (.val (.lit (.mutex mid))) body), _ => match w.mutexes.lookup mid with
      | none => none
      | some m => match m.acquire tid with
        | none => some (waitMutexWorld w tid t mid)
        | some held => some (acquireWorld w tid t mid body held)
    | .eval (.unlockE (.val (.lit (.mutex mid)))), _ => match w.mutexes.lookup mid with
      | none => none
      | some m => match m.release tid with
        | .ok next => some (releaseWorld w tid t mid next)
        | .error _ => some (illegalUnlockWorld w tid t)
    | .eval (.spawn body), _ =>
      if Captures.stackFree body && fresh w then some (spawnWorld w tid t body) else none
    | .eval (.get (.val (.lit (.future fid)))), _ => match w.futures.lookup fid with
      | none => none
      | some ⟨_,none⟩ => some (blockWorld w tid t fid)
      | some ⟨_,some result⟩ => some (observeWorld w tid t result)
    | .complete result, [] =>
      if tid = ⟨0⟩ then none
      else match w.futures.lookup ⟨tid.id⟩ with
        | some ⟨owner,none⟩ => if owner = tid then some (publishWorld w tid t result) else none
        | _ => none
    | _, _ => match Exceptions.step (loadThread w t) with
      | none => none
      | some c => some (localWorld w tid t c)

def step (tid : ThreadId) (w : World) : Option World :=
  if (mainResult w).isSome then none
  else do
    let t ← w.threads.lookup tid
    advance w tid t

/-- Independent per-thread rules. Helpers only build the resulting records;
the rules do not invoke advance or the executable concurrent step. -/
inductive ThreadStep : World → ThreadId → Thread → World → Prop where
  | local (running : t.status = .running) (proof : Exceptions.Step (loadThread w t) c) :
      ThreadStep w tid t (localWorld w tid t c)
  | newMutex (running : t.status = .running) (control : t.control = .eval .mutexNew)
      (unused : w.mutexes.lookup ⟨w.nextMutex⟩ = none) : ThreadStep w tid t (newMutexWorld w tid t)
  | lock (running : t.status = .running) (control : t.control = .eval (.lockE (.val (.lit (.mutex mid))) body))
      (lookup : w.mutexes.lookup mid = some m) (success : m.acquire tid = some held) :
      ThreadStep w tid t (acquireWorld w tid t mid body held)
  | waitLock (running : t.status = .running) (control : t.control = .eval (.lockE (.val (.lit (.mutex mid))) body))
      (lookup : w.mutexes.lookup mid = some m) (busy : m.acquire tid = none) :
      ThreadStep w tid t (waitMutexWorld w tid t mid)
  | retryLock (waiting : t.status = .waitingMutex mid) (free : w.mutexes.lookup mid = some .unlocked) :
      ThreadStep w tid t (putThread w tid {t with status := .running})
  | unlock (running : t.status = .running) (control : t.control = .eval (.unlockE (.val (.lit (.mutex mid)))))
      (lookup : w.mutexes.lookup mid = some m) (success : m.release tid = .ok next) :
      ThreadStep w tid t (releaseWorld w tid t mid next)
  | illegalUnlock (running : t.status = .running) (control : t.control = .eval (.unlockE (.val (.lit (.mutex mid)))))
      (lookup : w.mutexes.lookup mid = some m) (failure : m.release tid = .error err) :
      ThreadStep w tid t (illegalUnlockWorld w tid t)
  | spawn (running : t.status = .running) (control : t.control = .eval (.spawn body))
      (safe : Captures.stackFree body = true) (unused : fresh w = true) :
      ThreadStep w tid t (spawnWorld w tid t body)
  | block (running : t.status = .running) (control : t.control = .eval (.get (.val (.lit (.future fid)))))
      (pending : w.futures.lookup fid = some ⟨owner,none⟩) :
      ThreadStep w tid t (blockWorld w tid t fid)
  | get (running : t.status = .running) (control : t.control = .eval (.get (.val (.lit (.future fid)))))
      (ready : w.futures.lookup fid = some ⟨owner,some result⟩) :
      ThreadStep w tid t (observeWorld w tid t result)
  | wake (waiting : t.status = .waiting fid)
      (ready : w.futures.lookup fid = some ⟨owner,some result⟩) :
      ThreadStep w tid t (observeWorld w tid t result)
  | publish (running : t.status = .running) (control : t.control = .complete result)
      (empty : t.frames = []) (child : tid ≠ ⟨0⟩)
      (pending : w.futures.lookup ⟨tid.id⟩ = some ⟨tid,none⟩) :
      ThreadStep w tid t (publishWorld w tid t result)

inductive Step : World → World → Prop where
  | thread (active : mainResult w = none) (lookup : w.threads.lookup tid = some t)
      (proof : ThreadStep w tid t w') : Step w w'

inductive Steps : World → World → Prop where
  | refl : Steps w w
  | cons : Step w w' → Steps w' w'' → Steps w w''

def blockedOnly (w : World) : Bool :=
  w.threads.all (fun (_,t) => match t.status with
    | .running => false
    | .waitingMutex mid => match w.mutexes.lookup mid with
      | some (.held _ _) => true
      | _ => false
    | .finished => true
    | .waiting fid => match w.futures.lookup fid with
      | some ⟨_,none⟩ => true
      | _ => false) &&
  w.threads.any (fun (_,t) => match t.status with | .waiting _ | .waitingMutex _ => true | _ => false)

abbrev Scheduler := ThreadId → List ThreadId → ThreadId

def smallest : List ThreadId → ThreadId
  | [] => ⟨0⟩
  | first :: rest => rest.foldl (fun best next => if next.id < best.id then next else best) first

def roundRobin (previous : ThreadId) (choices : List ThreadId) : ThreadId :=
  let later := choices.filter (fun t => previous.id < t.id)
  smallest (if later.isEmpty then choices else later)

def mainFirst (_ : ThreadId) (choices : List ThreadId) : ThreadId :=
  smallest choices

def observedAction (fid : FutureId) : Completion → Race.Action
  | .returned _ => .observe fid
  | .raised _ => .observeFailed fid

/-- Called for a successful machine transition. Blocking, wake-to-retry and
inner recursive lock operations contribute no cross-thread ordering. -/
def eventFor (w : World) (tid : ThreadId) (t : Thread) (id : Nat) : Option Race.Event :=
  let action := fun a => some ({id, thread := tid, action := a} : Race.Event)
  let memory := fun (xs : List Race.Access) => if xs.isEmpty then none else
    some ({id, thread := tid, action := .memory, accesses := xs} : Race.Event)
  match t.status, t.control, t.frames with
  | .waiting fid, _, _ | .running, .eval (.get (.val (.lit (.future fid)))), _ => do
    let f ← w.futures.lookup fid
    let result ← f.result
    action (observedAction fid result)
  | .running, .eval (.spawn _), _ => action (.spawn ⟨w.nextThread⟩)
  | .running, .complete _, [] => action (.publish ⟨tid.id⟩)
  | .running, .eval (.lockE (.val (.lit (.mutex mid))) _), _ =>
    if w.mutexes.lookup mid = some .unlocked then action (.acquire mid) else none
  | .running, .eval (.unlockE (.val (.lit (.mutex mid)))), _ =>
    if w.mutexes.lookup mid = some (.held tid 0) then action (.release mid) else none
  | .running, .complete (.raised _), .ordinary (.popCtx slot) :: _ =>
    memory [⟨.stack tid slot none, .deallocate⟩]
  | .running, .eval (.free (.val (.lit (.ptr p)))), _ =>
    some ⟨id, tid, .freeRaw p, Race.rawCells p ((w.state.blocks.lookup ⟨p⟩).getD 0) .deallocate⟩
  | .running, .eval e, _ => memory (Race.accesses tid w.state e)
  | _, _, _ => none

def invalidAccess (w : World) (tid : ThreadId) : Option (Loc × Race.Kind) := do
  let t ← w.threads.lookup tid
  let .running := t.status | none
  let .eval e := t.control | none
  Race.invalidRaw w.state e

def enabled (w : World) : List ThreadId :=
  if (mainResult w).isSome then [] else
    (w.threads.map Prod.fst).filter (fun tid => (invalidAccess w tid).isSome || (step tid w).isSome)

inductive Diagnostic where
  | raceError (details : Race.Error)
  | unresolvedOrdering (details : Race.Error)
  | invalidMemory (thread : ThreadId) (address : Loc) (operation : Race.Kind)
  deriving Repr

/-- A conflict surviving both interpretations is definite. A conflict removed by
the failed-get edge depends on the unresolved ordering rule. -/
def verdict (history : List Race.Event) (e : Race.Event) : Option Diagnostic :=
  match Race.detect false history e with
  | none => none
  | some uncertain =>
    match Race.detect true history e with
    | some definite => some (.raceError definite)
    | none => some (.unresolvedOrdering uncertain)

def invalidVerdict (history : List Race.Event) (tid : ThreadId) (p : Loc)
    (kind : Race.Kind) : Diagnostic :=
  let retired := history.find? fun e => match e.action with
    | .freeRaw base => if kind = .deallocate then base == p else
        e.accesses.any (fun a => decide (a.cell = .raw p))
    | _ => false
  match retired with
  | none => .invalidMemory tid p kind
  | some _ =>
    let e : Race.Event := ⟨history.length, tid, .memory, [⟨.raw p, kind⟩]⟩
    (verdict history e).getD (.invalidMemory tid p kind)

/-- Checked transition of the concurrent machine; errors carry the pre-step world
in the runner. Pure successor construction has no externally visible effects. -/
def checkedStep (history : List Race.Event) (tid : ThreadId) (w : World) :
    Option (Except Diagnostic (World × List Race.Event)) := do
  if (mainResult w).isSome then none else
    if let some (p, kind) := invalidAccess w tid then
      some (.error (invalidVerdict history tid p kind))
    else
      let next ← step tid w
      let t ← w.threads.lookup tid
      match eventFor w tid t history.length with
      | none => some (.ok (next, history))
      | some e => match verdict history e with
        | some err => some (.error err)
        | none => some (.ok (next, e :: history))

inductive RunResult where
  | done (value : Val) (world : World)
  | raised (exn : ExceptionId) (world : World)
  | deadlock (world : World)
  | stuck (world : World)
  | timeout (world : World)
  | diagnostic (reason : Diagnostic) (world : World)
  | invalidSchedule (tid : ThreadId) (world : World)
  | invalidDeclarations
  | invalidCapture (errors : List String)
  deriving Repr

def runTrace (scheduler : Scheduler) : Nat → ThreadId → World → List Race.Event → RunResult
  | 0, _, w, _ => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => .timeout w
  | n+1, previous, w, history => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => match enabled w with
        | [] => if blockedOnly w then .deadlock w else .stuck w
        | tid :: rest =>
          let chosen := scheduler previous (tid :: rest)
          if (tid :: rest).contains chosen then
            match checkedStep history chosen w with
            | some (.ok (next, trace)) => runTrace scheduler n chosen next trace
            | some (.error err) => .diagnostic err w
            | none => .invalidSchedule chosen w
          else .invalidSchedule chosen w

def runWorld (scheduler : Scheduler) (fuel : Nat) (previous : ThreadId) (w : World) : RunResult :=
  runTrace scheduler fuel previous w []

def runWith (scheduler : Scheduler) (fuel : Nat) (e : Expr) (s : State := stateInit) : RunResult :=
  if !Exceptions.validDeclarations s.exceptionTypes then .invalidDeclarations
  else match Captures.check e with
    | [] => runWorld scheduler fuel ⟨0⟩ (start e s)
    | errors => .invalidCapture errors

def run (fuel : Nat) (e : Expr) (s : State := stateInit) : RunResult :=
  runWith roundRobin fuel e s

end Cjr.Concurrent

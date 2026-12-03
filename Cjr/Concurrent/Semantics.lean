import Cjr.Exceptions.Properties
import Cjr.Concurrent.Captures
import Cjr.Concurrent.Mutex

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

def enabled (w : World) : List ThreadId :=
  (w.threads.map Prod.fst).filter (fun tid => (step tid w).isSome)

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

inductive RunResult where
  | done (value : Val) (world : World)
  | raised (exn : ExceptionId) (world : World)
  | deadlock (world : World)
  | stuck (world : World)
  | timeout (world : World)
  | invalidSchedule (tid : ThreadId) (world : World)
  | invalidDeclarations
  | invalidCapture (errors : List String)
  deriving Repr

def runWorld (scheduler : Scheduler) : Nat → ThreadId → World → RunResult
  | 0, _, w => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => .timeout w
  | n+1, previous, w => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => match enabled w with
        | [] => if blockedOnly w then .deadlock w else .stuck w
        | tid :: rest =>
          let chosen := scheduler previous (tid :: rest)
          if (tid :: rest).contains chosen then
            match step chosen w with
            | some w' => runWorld scheduler n chosen w'
            | none => .invalidSchedule chosen w
          else .invalidSchedule chosen w

def runWith (scheduler : Scheduler) (fuel : Nat) (e : Expr) (s : State := stateInit) : RunResult :=
  if !Exceptions.validDeclarations s.exceptionTypes then .invalidDeclarations
  else match Captures.check e with
    | [] => runWorld scheduler fuel ⟨0⟩ (start e s)
    | errors => .invalidCapture errors

def run (fuel : Nat) (e : Expr) (s : State := stateInit) : RunResult :=
  runWith roundRobin fuel e s

end Cjr.Concurrent

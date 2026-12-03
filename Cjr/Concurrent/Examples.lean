import Cjr.Concurrent.Properties
import Cjr.Exceptions.Examples

namespace Cjr.Concurrent.Examples
open Exceptions.Examples (int unit first second typed same declarations initial)

def getVar (x : String) : Expr := .get (.var x)
def bindFuture (x : String) (child continuation : Expr) : Expr := .letE (some x) (.spawn child) continuation

def basic : Expr := .get (.spawn (int 42))
def repeated : Expr := bindFuture "f" (int 42) (.binOp .plus (getVar "f") (getVar "f"))
def nested : Expr := .get (.spawn (.get (.spawn (int 42))))
def multipleWaiters : Expr := bindFuture "shared" (int 21)
  (bindFuture "a" (getVar "shared") (bindFuture "b" (getVar "shared")
    (.binOp .plus (getVar "a") (getVar "b"))))
def independent : Expr := bindFuture "a" (.get (.spawn (int 7)))
  (bindFuture "b" (int 35) (.binOp .plus (getVar "a") (getVar "b")))

def failedRepeated : Expr := .varBind "count" (int 0) (.letE (some "original") first
  (bindFuture "f" (.throwE (.var "original"))
    (.seq (.tryE (getVar "f") [.handler [] (some "e")
      (.assign "count" (.binOp .plus (.var "count") (same (.var "e") (.var "original"))))] none)
      (.seq (.tryE (getVar "f") [.handler [] (some "e")
        (.assign "count" (.binOp .plus (.var "count") (same (.var "e") (.var "original"))))] none)
        (.var "count")))))

def failedFinally : Expr := .letE (some "original") first
  (bindFuture "f" (.tryE (.throwE (.var "original")) [] (some second))
    (.tryE (getVar "f") [.handler [] (some "e") (same (.var "e") (.var "original"))] none))

def privateStacks : Expr := .varBind "x" (int 5)
  (bindFuture "f" (.varBind "x" (int 9) (.var "x")) (.binOp .plus (getVar "f") (.var "x")))

def snapshot : Expr := .varBind "x" (int 7)
  (.letE (some "copy") (.var "x") (bindFuture "f" (.var "copy")
    (.seq (.assign "x" (int 99)) (getVar "f"))))

def immutableClosure : Expr := .letE (some "base") (int 40)
  (.letE (some "compute") (.recE none none (.binOp .plus (.var "base") (int 2)))
    (.letE (some "alias") (.var "compute") (.get (.spawn (.app (.var "alias") unit)))))

def returnedClosure : Expr := .app (.get (.spawn (.recE none none (int 42)))) unit

def returnedObject : Expr := .letE (some "box") (.new [] [int 4])
  (bindFuture "f" (.seq (.fieldStore (.var "box") 0 (int 42)) (.var "box"))
    (.letE (some "received") (getVar "f")
      (.ifE (.binOp .refEq (.var "received") (getVar "f")) (.fieldLoad (.var "received") 0) (int 0))))

def operandEffect : Expr := .varBind "count" (int 0)
  (.letE (some "answer") (.get (.seq (.assign "count" (int 1)) (.spawn (int 42))))
    (.binOp .plus (.var "answer") (.var "count")))

def operandThrow : Expr := .tryE
  (.get (.tryE (.throwE first) [typed "SecondException" (.spawn (int 99))] none))
  [typed "FirstException" (int 7)] none

def mainExit : Expr := bindFuture "pending" (.whileE (.val (.lit (.bool true))) unit) (int 7)
def mainRaised : Expr := .seq (.spawn (.whileE (.val (.lit (.bool true))) unit)) (.throwE first)

def distinctFutures : Expr := bindFuture "a" (int 20) (bindFuture "b" (int 22)
  (.ifE (.binOp .refEq (.var "a") (.var "b")) (int 0) (.binOp .plus (getVar "a") (getVar "b"))))

private def m : Expr := .var "m"
private def withMutex (body : Expr) : Expr := .letE (some "m") .mutexNew body
private def guarded (body : Expr) : Expr := .lockE m (some body)
private def illegal (body : Expr) : Expr :=
  .tryE body [typed Exceptions.illegalSynchronization (int 42)] none

/-- Two read/modify/write critical sections on the same shared object. -/
def mutexCounter : Expr :=
  let box := Expr.var "box"
  let increment := guarded (.fieldStore box 0 (.binOp .plus (.fieldLoad box 0) (int 1)))
  withMutex (.letE (some "box") (.new [] [int 40])
    (bindFuture "f" increment (.seq increment (.seq (getVar "f") (.fieldLoad box 0)))))

def mutexNested : Expr := withMutex
  (.seq (.lockE m none) (.seq (guarded (guarded unit)) (.seq (.unlockE m) (int 42))))

def distinctMutexes : Expr := withMutex (.letE (some "other") .mutexNew
  (.ifE (.binOp .refEq m (.var "other")) (int 0)
    (guarded (.get (.spawn (.lockE (.var "other") (some (int 42))))))))

def nonownerUnlock : Expr := withMutex (guarded (.get (.spawn
  (illegal (.seq (.unlockE m) (int 0))))))

def failedGuard : Expr := withMutex (.letE (some "original") first
  (bindFuture "failed" (guarded (.throwE (.var "original")))
    (.tryE (.seq (getVar "failed") (int 0))
      [.handler ["FirstException"] (some "e")
        (guarded (same (.var "original") (.var "e")))] none)))

def failedCleanup : Expr := withMutex (illegal
  (guarded (.seq (.unlockE m) (.throwE first))))

def mutexPrograms : List (String × Expr × Int × Nat) :=
  [("mutex_counter", mutexCounter, 42, 0), ("mutex_nested", mutexNested, 42, 0),
   ("mutex_distinct", distinctMutexes, 42, 0), ("mutex_nonowner", nonownerUnlock, 42, 0),
   ("mutex_failed_child", failedGuard, 1, 1), ("mutex_cleanup_failure", failedCleanup, 42, 0)]

/-- Intentionally unordered writes, for the Lean diagnostic only. -/
def racingWrites : Expr := .letE (some "box") (.new [] [int 0])
  (bindFuture "a" (.fieldStore (.var "box") 0 (int 1))
    (bindFuture "b" (.fieldStore (.var "box") 0 (int 2)) (.seq (getVar "a") (getVar "b"))))

/-- The child publishes a failure after cleanup. The parent uses the same lock
to read the shared value, independent of the ordering of a failed get. -/
def sharedRecovery : Expr := Id.run do
  let box := Expr.var "box"
  let read := Expr.fieldLoad box 0
  let update := Expr.seq (.fieldStore box 0 (int 40)) (.throwE (.var "original"))
  let cleanup := Expr.fieldStore box 0 (.binOp .plus read (int 2))
  let child := guarded (.tryE update [] (some cleanup))
  let recover := guarded (.ifE (.binOp .refEq (.var "caught") (.var "original")) read (int 0))
  return withMutex (.letE (some "box") (.new [] [int 0]) (.letE (some "original") first
    (bindFuture "failed" child (.tryE (.seq (getVar "failed") (int 0))
      [.handler ["FirstException"] (some "caught") recover] none))))

def programs : List (String × Expr × Int × Nat) :=
  [("spawn_get", basic, 42, 0), ("repeat_get", repeated, 84, 0), ("nested_spawn", nested, 42, 0),
   ("multiple_waiters", multipleWaiters, 42, 0), ("independent_threads", independent, 42, 0),
   ("failed_repeat", failedRepeated, 2, 1), ("failed_finally", failedFinally, 1, 1),
   ("private_stacks", privateStacks, 14, 0), ("immutable_snapshot", snapshot, 7, 0),
   ("immutable_closure", immutableClosure, 42, 0), ("returned_closure", returnedClosure, 42, 0),
   ("returned_object", returnedObject, 42, 0), ("get_operand_effect", operandEffect, 43, 0),
   ("get_operand_throw", operandThrow, 7, 0), ("main_exit", mainExit, 7, 0),
   ("distinct_futures", distinctFutures, 42, 0), ("shared_recovery", sharedRecovery, 42, 1)]

def sourceProgram (body : Expr) : Cangjie.Prog :=
  {exceptionTypes := declarations,
   classes := [⟨"ThreadBox", [("value", "Int64")]⟩],
   fns := [{name := "runCase", body := body, ret := "Int64"}],
   main := .seq (.app (.recE none none body) unit) unit}

def directCapture : Expr := .varBind "x" (int 1) (.get (.spawn (.var "x")))
def transitiveCapture : Expr := .varBind "x" (int 1)
  (.letE (some "read") (.recE none none (.var "x"))
    (.letE (some "alias") (.var "read") (.get (.spawn (.app (.var "alias") unit)))))
def nestedCapture : Expr := .get (.spawn (.varBind "x" (int 1) (.get (.spawn (.var "x")))))

def returns (scheduler : Scheduler) (e : Expr) (expected : Int) : Bool :=
  match runWith scheduler 10000 e initial with
  | .done (.lit (.int n)) w => n == expected && w.state.stack.isEmpty &&
      (w.threads.lookup ⟨0⟩).any (fun t => t.stack.isEmpty)
  | _ => false

example : returns roundRobin repeated 84 = true := by decide
example : returns roundRobin privateStacks 14 = true := by decide
example : (Captures.check directCapture).isEmpty = false := by decide
example : (Captures.check transitiveCapture).isEmpty = false := by decide
example : (Captures.check snapshot).isEmpty = true := by decide

end Cjr.Concurrent.Examples

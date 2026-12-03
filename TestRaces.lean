import Cjr.Concurrent.Examples

open Cjr Cjr.Concurrent
open Cjr.Exceptions.Examples (int unit first initial)
open Cjr.Concurrent.Examples (bindFuture getVar)

private def box := Expr.var "box"
private def withBox (e : Expr) := Expr.letE (some "box") (.new [] [int 0, int 0]) e
private def readAt (i : Nat) := Expr.fieldLoad box i
private def writeAt (i : Nat) (n : Int) := Expr.fieldStore box i (int n)
private def siblings (a b : Expr) :=
  bindFuture "a" a (bindFuture "b" b (.seq (getVar "a") (.seq (getVar "b") unit)))
private def raw := Expr.var "raw"
private def offset := Expr.offset raw (int 1)
private def withRaw (body : Expr) := Expr.letE (some "raw") (.alloc (int 2)) body
private def withLock (name : String) (body : Expr) := Expr.letE (some name) .mutexNew body
private def guarded (name : String) (body : Expr) := Expr.lockE (.var name) (some body)
private def execute (e : Expr) := runWith mainFirst 5000 e initial

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError ("Race check failed: " ++ name))

private def finished (e : Expr) := match execute e with | .done .. => true | _ => false

private def reports (e : Expr) (cell : Race.Cell) (a b : Race.Kind) : Bool :=
  match execute e with
  | .diagnostic (.raceError err) _ =>
    decide (err.first = ⟨cell, a⟩ ∧ err.second = ⟨cell, b⟩ ∧
      err.prior.thread ≠ err.attempted.thread ∧ err.prior.id < err.attempted.id)
  | _ => false

def main : IO Unit := do
  let cell := Race.Cell.object ⟨0⟩ 0
  let ww := withBox (siblings (writeAt 0 1) (writeAt 0 2))
  check "write/write witnesses" (reports ww cell .write .write)
  check "the attempted store has not changed memory" (match execute ww with
    | .diagnostic (.raceError _) w => w.state.obj.lookup (⟨0⟩,0) == some (.lit (.int 1))
    | _ => false)
  check "read/write" (reports (withBox (siblings (readAt 0) (writeAt 0 1))) cell .read .write)
  check "read/read with initialization published by spawn" (finished (withBox (siblings (readAt 0) (readAt 0))))
  check "distinct object fields" (finished (withBox (siblings (writeAt 0 1) (writeAt 1 2))))
  check "object alias" (reports (withBox (.letE (some "alias") box
    (siblings (.fieldStore (.var "alias") 0 (int 1)) (readAt 0)))) cell .write .read)
  check "exception handler cannot catch a race"
    (reports (.tryE ww [.handler [] none unit] none) cell .write .write)
  check "same mutex" (finished (withBox (withLock "m"
    (siblings (guarded "m" (writeAt 0 1)) (guarded "m" (readAt 0))))))
  check "different mutexes" (reports (withBox (withLock "m" (withLock "n"
    (siblings (guarded "m" (writeAt 0 1)) (guarded "n" (readAt 0)))))) cell .write .read)
  check "transitive get then spawn" (finished (withBox
    (.seq (.get (.spawn (writeAt 0 1))) (.get (.spawn (readAt 0))))))
  let failed := Expr.seq (writeAt 0 1) (.throwE first)
  let afterFailure := fun child handler => bindFuture "f" child
    (.tryE (getVar "f") [.handler [] none handler] none)
  check "failed get alone leaves ordering unresolved"
    (match execute (withBox (afterFailure failed (readAt 0))) with
     | .diagnostic (.unresolvedOrdering err) _ => decide (err.second.cell = cell)
     | _ => false)
  check "exceptional unlock supplies independent ordering" (finished (withBox
    (withLock "m" (afterFailure (guarded "m" failed) (guarded "m" (readAt 0))))))
  check "pointer alias" (reports (withRaw (siblings (.store offset (int 1))
    (.load (.offset raw (int 1))))) (.raw 1) .write .read)
  check "distinct raw cells" (finished (withRaw (siblings (.store raw (int 1)) (.load offset))))
  check "unordered read then free" (reports (withRaw (siblings (.load offset) (.free raw)))
    (.raw 1) .read .deallocate)
  check "unordered free then read of interior cell"
    (reports (withRaw (siblings (.free raw) (.load offset))) (.raw 1) .deallocate .read)
  check "ordered use after free is invalid memory"
    (match execute (withRaw (.seq (.get (.spawn (.free raw))) (.load offset))) with
     | .diagnostic (.invalidMemory _ 1 .read) _ => true | _ => false)
  check "interior free is invalid" (match execute (withRaw (.free offset)) with
    | .diagnostic (.invalidMemory _ 1 .deallocate) _ => true | _ => false)
  check "unordered double free" (reports (withRaw (siblings (.free raw) (.free raw)))
    (.raw 0) .deallocate .deallocate)
  check "unordered initialization of raw memory"
    (reports (siblings (.alloc (int 2)) (.load (.val (.lit (.ptr 1))))) (.raw 1) .initialize .read)
  check "unordered initialization of object field"
    (reports (siblings (.new [] [int 7]) (.fieldLoad (.val (.lit (.obj 0))) 0)) cell .initialize .read)
  check "unordered free then write" (reports (withRaw (siblings (.free raw) (.store offset (int 3))))
    (.raw 1) .deallocate .write)
  check "raw invalid address" (match execute (.load (.val (.lit (.ptr 99)))) with
    | .diagnostic (.invalidMemory _ 99 .read) _ => true | _ => false)
  check "failed get without conflicting accesses is allowed"
    (finished (withBox (afterFailure failed (readAt 1))))
  check "fresh allocation after free" (finished (withRaw (.seq (.get (.spawn (.free raw)))
    (.letE (some "new") (.alloc (int 1)) (.load (.var "new"))))))
  check "stack whole/field overlap; separate fields and thread stacks"
    (Race.overlaps (.stack ⟨0⟩ ⟨3⟩ none) (.stack ⟨0⟩ ⟨3⟩ (some 1)) &&
     !Race.overlaps (.stack ⟨0⟩ ⟨3⟩ (some 0)) (.stack ⟨0⟩ ⟨3⟩ (some 1)) &&
     !Race.overlaps (.stack ⟨0⟩ ⟨3⟩ none) (.stack ⟨1⟩ ⟨3⟩ none))
  IO.println "Race checks passed for conflicting accesses, synchronization, failed futures and memory lifetimes."

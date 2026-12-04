import Cjr.Concurrent.Examples.Common

namespace Cjr.Concurrent.Examples.Memory
open Exceptions.Examples (int unit first)

def box := Expr.var "box"
def withBox (e : Expr) := Expr.letE (some "box") (.new [] [int 0, int 0]) e
def readAt (i : Nat) := Expr.fieldLoad box i
def writeAt (i : Nat) (n : Int) := Expr.fieldStore box i (int n)
def siblings (a b : Expr) :=
  bindFuture "a" a (bindFuture "b" b (.seq (getVar "a") (.seq (getVar "b") unit)))
def raw := Expr.var "raw"
def offset := Expr.offset raw (int 1)
def withRaw (body : Expr) := Expr.letE (some "raw") (.alloc (int 2)) body
def withLock (name : String) (body : Expr) := Expr.letE (some name) .mutexNew body
def guarded (name : String) (body : Expr) := Expr.lockE (.var name) (some body)

def failedWrite := Expr.seq (writeAt 0 1) (.throwE first)
def afterFailure (child handler : Expr) := bindFuture "f" child
  (.tryE (getVar "f") [.handler [] none handler] none)

/-- The parent reads the field after catching the failed get, with no independent synchronization. -/
def failedGetRead := withBox (afterFailure failedWrite (readAt 0))

/-- One sibling frees a two-cell allocation while the other reads its interior. -/
def freeRead := withRaw (siblings (.free raw) (.load offset))

end Cjr.Concurrent.Examples.Memory

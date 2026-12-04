import Cjr.Concurrent.Examples.Threads

namespace Cjr.Concurrent.Emission
open Examples (sourceProgram bindFuture getVar)
open Exceptions.Examples (int unit first)

/-- The result contract covers serializations of the source program's critical sections. -/
structure Case where
  name : String
  body : Expr
  program : Cangjie.Prog
  permitted : List Int

def nestedParameter : Case := Id.run do
  let read : Expr := .fieldLoad (.get (.get (.var "pending"))) 0
  let body := Expr.app (.recE none (some "pending") read) (.spawn (.spawn (.new [] [int 42])))
  let program := sourceProgram body
  let helper : Cangjie.Fn := {
    name := "readNested", arg := some "pending", body := read,
    tys := ["Future<Future<ThreadBox>>"], ret := "Int64"}
  return ⟨"nested_future_parameter", body, {program with fns := helper :: program.fns}, [42]⟩

def futureField : Case := Id.run do
  let body := Expr.letE (some "holder") (.new [] [.spawn (.new [] [int 42]), .mutexNew])
    (.lockE (.fieldLoad (.var "holder") 1)
      (some (.fieldLoad (.get (.fieldLoad (.var "holder") 0)) 0)))
  let program := sourceProgram body
  return ⟨"future_in_field", body, {program with classes := program.classes ++
    [⟨"Holder", [("pending", "Future<ThreadBox>"), ("guard", "Mutex")]⟩]}, [42]⟩

def restoredPointer : Case := Id.run do
  let placeholder := Expr.val (.lit (.ptr 100))
  let update := Cangjie.renamePtr 100 "p" (.get (.spawn (.lockE .mutexNew (some
    (.tryE (.throwE first) [.handler [] none (.store placeholder (int 40))]
      (some (.store placeholder (.binOp .plus (.load placeholder) (int 2)))))))))
  let body := Expr.letE (some "p") (.alloc (int 1)) (.seq update
    (.letE (some "result") (.load (.var "p")) (.seq (.free (.var "p")) (.var "result"))))
  return ⟨"transformed_cleanup", body, sourceProgram body, [42]⟩

def lastWriter : Case := Id.run do
  let box := Expr.var "box"
  let store := fun n => Expr.lockE (.var "m") (some (.fieldStore box 0 (int n)))
  let body := Expr.letE (some "box") (.new [] [int 0]) (.letE (some "m") .mutexNew
    (bindFuture "f" (store 1) (.seq (store 2) (.seq (getVar "f") (.fieldLoad box 0)))))
  return ⟨"serialized_writers", body, sourceProgram body, [1, 2]⟩

def recoveredFuture : Case := Id.run do
  let pending := Expr.tryE (.throwE first)
    [.handler ["FirstException"] none (.spawn (.new [] [int 42]))] (some unit)
  let body := Expr.letE (some "pending") pending (.fieldLoad (getVar "pending") 0)
  return ⟨"future_from_catch", body, sourceProgram body, [42]⟩

def cases := [nestedParameter, futureField, restoredPointer, lastWriter, recoveredFuture]

end Cjr.Concurrent.Emission

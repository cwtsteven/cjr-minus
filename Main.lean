import Cjr
open Cjr Cjr.Examples

def demo : IO Unit := do
  for (name, program) in [
    ("factorial(5)", .app factorial (int 5)),
    ("mutable counter", counter),
    ("raw memory round trip", rawRoundTrip),
    ("object fields", objectRoundTrip),
    ("mutable struct", structRoundTrip)] do
    match run 200 program stateInit with
    | .done v s => IO.println s!"{name}: {repr v}; next={s.next}, stack={s.stack.length}, raw={s.raw.length}, blocks={s.blocks.length}, fields={s.obj.length}"
    | .stuck e _ => throw (IO.userError s!"{name}: stuck at {repr e}")
    | .timeout _ _ => throw (IO.userError s!"{name}: exhausted fuel")

def printablePrograms : List (String × Cjr.Cangjie.Prog) :=
  Cjr.Cangjie.Examples.programs ++ [("linked_list",Cjr.LinkedList.program),("list_iterator",Cjr.LinkedList.Iterator.program),("mergesort",Cjr.LinkedList.MergeSort.program)] ++
  Cjr.Exceptions.Examples.programs.map (fun (name,body,_) => ("exception_" ++ name, Cjr.Exceptions.Examples.sourceProgram body))
  ++ (Cjr.Concurrent.Examples.programs ++ Cjr.Concurrent.Examples.mutexPrograms).map (fun (name,body,_,_) => ("thread_" ++ name, Cjr.Concurrent.Examples.sourceProgram body))

  ++ Cjr.Concurrent.Emission.cases.map (fun c => ("thread_" ++ c.name, c.program))
  ++ Cjr.Concurrent.Examples.Native.programs.map (fun (name, p) => ("litmus_" ++ name, p))

/-- Emit a complete named sample to stdout or a .cj file. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => demo
  | ["--exceptions"] =>
    for (name, body, _) in Cjr.Exceptions.Examples.programs do
      match Cjr.Exceptions.run 2000 body Cjr.Exceptions.Examples.initial with
      | .done v _ => IO.println s!"{name}: {repr v}"
      | result => throw (IO.userError s!"{name}: {repr result}")
  | ["--races"] =>
    match Cjr.Concurrent.run 1000 Cjr.Concurrent.Examples.racingWrites with
    | .diagnostic (.raceError err) _ =>
      IO.println s!"RaceError on {repr err.second.cell}"
      IO.println s!"event {err.prior.id}, thread {err.prior.thread.id}, {repr err.first.kind}"
      IO.println s!"event {err.attempted.id}, thread {err.attempted.thread.id}, {repr err.second.kind}"
    | result => throw (IO.userError s!"Unexpected race example result: {repr result}")
  | ["--threads"] =>
    for (name, body, _, _) in (Cjr.Concurrent.Examples.programs ++ Cjr.Concurrent.Examples.mutexPrograms) do
      match Cjr.Concurrent.run 10000 body Cjr.Exceptions.Examples.initial with
      | .done v _ => IO.println s!"{name}: {repr v}"
      | result => throw (IO.userError s!"{name}: {repr result}")
  | ["--list"] =>
    for (name, _) in printablePrograms do IO.println name
  | "--emit" :: name :: rest =>
    let some (_, p) := printablePrograms.find? (·.1 == name)
      | throw (IO.userError s!"Unknown program: {name}. Use --list.")
    let source ← match Cjr.Cangjie.emit p with
      | .ok s => pure s
      | .error errors => throw (IO.userError (String.intercalate "\n" errors))
    match rest with
    | [] => IO.print source
    | [path] => IO.FS.writeFile path source
    | _ => throw (IO.userError "Usage: cjr --emit NAME [OUTPUT.cj]")
  | _ => throw (IO.userError "Usage: cjr [--exceptions | --threads | --races | --list | --emit NAME [OUTPUT.cj]]")

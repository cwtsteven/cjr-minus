import Host

namespace Cjr.Webview.Host
open Concurrent
set_option smartUnfolding false

structure RunState where
  machine : Machine
  history : List Race.Event := []
  calls : List (ThreadId × Op × List Val × Input) := []
  deriving Repr

def advanceWith (s : RunState) (tid : ThreadId) (i : Input) : Option RunState := do
  let (m, a) ← transition s.machine tid i
  let h := match event s.machine tid s.history.length with
    | some ev => ev :: s.history
    | none => s.history
  let calls := match a with
    | .silent => s.calls
    | .call op vs inp => (tid,op,vs,inp) :: s.calls
  return ⟨m,h,calls⟩

inductive Prefix : RunState → RunState → Prop where
  | refl : Prefix s s
  | snoc : Prefix s t → advanceWith t tid i = some u → Prefix s u

theorem Prefix.trans (a : Prefix s t) (b : Prefix t u) : Prefix s u := by
  induction b with
  | refl => exact a
  | snoc _ step ih => exact .snoc ih step

def stepsUntil (stop : RunState → Bool) (tid : ThreadId) (i : Input) :
    Nat → RunState → RunState
  | 0, s => s
  | n+1, s => if stop s then s else match advanceWith s tid i with
    | none => s
    | some t => stepsUntil stop tid i n t

theorem stepsUntil_prefix (stop tid i n s) : Prefix s (stepsUntil stop tid i n s) := by
  induction n generalizing s with
  | zero => exact .refl
  | succ n ih =>
    simp only [stepsUntil]
    split
    · exact .refl
    · split
      · exact .refl
      · rename_i t ht; exact (Prefix.snoc .refl ht).trans (ih t)

end Cjr.Webview.Host

import Cjr.Concurrent.Semantics

namespace Cjr.Concurrent.Verification

/-- A fresh selection policy at each step can encode any sequence of enabled choices,
including different choices on repeated visits to the same enabled list. -/
abbrev ScheduleSeries := Nat → Scheduler

def runSeries : ScheduleSeries → Nat → ThreadId → World → List Race.Event → RunResult
  | _, 0, _, w, _ => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => .timeout w
  | series, n+1, previous, w, history => match mainResult w with
    | some (.returned v) => .done v w
    | some (.raised exn) => .raised exn w
    | none => match enabled w with
        | [] => if blockedOnly w then .deadlock w else .stuck w
        | tid :: rest =>
          let chosen := series 0 previous (tid :: rest)
          if (tid :: rest).contains chosen then
            match checkedStep history chosen w with
            | some (.ok (next, trace)) => runSeries (fun i => series (i+1)) n chosen next trace
            | some (.error err) => .diagnostic err w
            | none => .invalidSchedule chosen w
          else .invalidSchedule chosen w

def runWithSeries (series : ScheduleSeries) (fuel : Nat) (e : Expr) (s : State := stateInit) : RunResult :=
  if !Exceptions.validDeclarations s.exceptionTypes then .invalidDeclarations
  else match Captures.check e with
    | [] => runSeries series fuel ⟨0⟩ (start e s) []
    | errors => .invalidCapture errors

/-- Constant policies recover the original executable machine, with the full result and world. -/
@[simp] theorem runSeries_constant (sc : Scheduler) (fuel prev w h) :
    runSeries (fun _ => sc) fuel prev w h = runTrace sc fuel prev w h := by
  induction fuel generalizing prev w h with
  | zero => rfl
  | succ f ih =>
    cases main : mainResult w with
    | some c => cases c <;> simp [runSeries,runTrace,main]
    | none =>
      cases cs : enabled w with
      | nil => simp [runSeries,runTrace,main,cs]
      | cons k ks =>
        simp only [runSeries, runTrace, main, cs]
        split
        · cases step : checkedStep h (sc prev (k::ks)) w with
          | none => rfl
          | some a =>
            cases a with
            | error d => rfl
            | ok p => obtain ⟨n,tr⟩ := p; exact ih _ _ _
        · rfl

@[simp] theorem runWithSeries_constant (sc : Scheduler) (fuel e s) :
    runWithSeries (fun _ => sc) fuel e s = runWith sc fuel e s := by
  cases h : Captures.check e <;> simp [runWithSeries,runWith,runWorld,h]

end Cjr.Concurrent.Verification

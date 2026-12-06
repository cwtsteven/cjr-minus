import EventDelivery

/-! One allocated view. Each successful mutation is one critical section.
A stream transmits the immutable image captured under the view lock. -/
namespace Cjr.Webview.Protocol
open Concurrent Delivery

inductive ControlKind where
  | label | button | slider (low high : Int)
  deriving DecidableEq

structure Widget where
  id : Int
  kind : ControlKind
  caption : Val
  enabled : Bool := true
  value : Int := 0

inductive Mutation where
  | add (widget : Widget)
  | text (id : Int) (caption : Val)
  | enable (id : Int) (on : Bool)
  | value (id newValue : Int)

def modify (id : Int) (f : Widget → Option Widget) : List Widget → Option (List Widget)
  | [] => none
  | w :: ws => if w.id = id then (f w).map (· :: ws) else (modify id f ws).map (w :: ·)

def applyMutation (ws : List Widget) : Mutation → Option (List Widget)
  | .add w => do
    guard (!(ws.any (fun x => x.id == w.id)) && w.enabled)
    match w.kind with
    | .slider low high => guard (low ≤ w.value && w.value ≤ high)
    | _ => pure ()
    return ws ++ [w]
  | .text id v => modify id (fun w => some {w with caption := v}) ws
  | .enable id on => modify id (fun w => some {w with enabled := on}) ws
  | .value id v => modify id (fun w => do
      let .slider l h := w.kind | none
      guard (l ≤ v && v ≤ h)
      return {w with value := v}) ws

def submit (ws : List Widget) (p : Payload) : Option (List Widget) := do
  let id := match p with | .click id | .change id _ => id
  let w ← ws.find? (fun w => w.id == id)
  guard w.enabled
  match p,w.kind with
  | .click _,.button => return ws
  | .change _ v,.slider .. => applyMutation ws (.value id v)
  | _,_ => none

structure View where
  queue : Queue := {}
  widgets : List Widget := []
  revision : Nat := 0

inductive Action where
  | edit (m : Mutation)
  | form (p : Payload)
  | poll (who : ThreadId)
  | close
  | capture (socket : Nat)
  | send (socket : Nat)
  | idle

def queueAction (v : View) : Action → Delivery.Action
  | .form p => if (submit v.widgets p).isSome then .accept p else .idle
  | .poll t => .poll t
  | .close => .close
  | _ => .idle

def commit (v : View) (result : Option (List Widget)) : View :=
  match result with
  | none => v
  | some ws => {v with widgets := ws, revision := v.revision+1}

def change (v : View) (a : Action) : View :=
  let edited := match a with
    | .edit m => commit v (applyMutation v.widgets m)
    | .form p => if v.queue.closed then v else commit v (submit v.widgets p)
    | .close => if v.queue.closed then v else {v with revision := v.revision+1}
    | _ => v
  {edited with queue := Delivery.step v.queue (queueAction v a)}

structure Frame where
  revision : Nat
  closed : Bool
  widgets : List Widget

def image (v : View) : Frame := ⟨v.revision,v.queue.closed,if v.queue.closed then [] else v.widgets⟩

structure State where
  view : View := {}
  inFlight : Nat → Option Frame := fun _ => none

def step (s : State) (a : Action) : State :=
  let slots := match a with
    | .capture j => fun k => if k = j then (s.inFlight k).orElse (fun _ => some (image s.view)) else s.inFlight k
    | .send j => fun k => if k = j then none else s.inFlight k
    | _ => s.inFlight
  ⟨change s.view a, slots⟩

def run (a : Nat → Action) : Nat → State
  | 0 => {}
  | n+1 => step (run a n) (a n)

/-- The queue liveness and safety theorems apply to the very same UI histories. -/
theorem queue_projection (a : Nat → Action) (n : Nat) :
    (run a n).view.queue = Delivery.run (fun k => queueAction (run a k).view (a k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => change Delivery.step _ _ = Delivery.step _ _; rw [ih]

theorem snapshot_after_last_send (a : Nat → Action) {socket n frame}
    (sent : (run a n).inFlight socket = some frame) :
    ∃ k < n, a k = .capture socket ∧ image (run a k).view = frame ∧
    ∀ j, k ≤ j → j < n → a j ≠ .send socket := by
  induction n with
  | zero => cases sent
  | succ n ih =>
    have carry (old : (run a n).inFlight socket = some frame) (noSend : a n ≠ .send socket) :
        ∃ k < n+1, a k = .capture socket ∧ image (run a k).view = frame ∧
          ∀ j, k ≤ j → j < n+1 → a j ≠ .send socket := by
      obtain ⟨k,lt,cap,frameEq,since⟩ := ih old
      refine ⟨k,by omega,cap,frameEq,?_⟩
      intro j kj jn
      by_cases h : j = n
      · simpa [h] using noSend
      · exact since j kj (by omega)
    cases act : a n <;> simp only [run,act,step] at sent
    all_goals first | exact carry sent (by simp [act]) | skip
    case capture j =>
      by_cases same : socket = j
      · subst j
        cases old : (run a n).inFlight socket with
        | none =>
          refine ⟨n,by omega,act,by simpa [old] using sent,?_⟩
          intro j lower upper
          have : j = n := by omega
          simp [this,act]
        | some x => exact carry (by simpa [old] using sent) (by simp [act])
      · exact carry (by simpa [same] using sent) (by simp [act])
    case send j =>
      by_cases same : socket = j
      · simp [same] at sent
      · exact carry (by simpa [same] using sent) (by simp [act,Ne.symm same])

def output (s : State) : Action → Option Frame
  | .send j => s.inFlight j
  | _ => none

theorem snapshot_origin (a : Nat → Action) {n socket frame}
    (sent : output (run a n) (.send socket) = some frame) :
    ∃ k < n, a k = .capture socket ∧ image (run a k).view = frame := by
  obtain ⟨k,h,c,f,_⟩ := snapshot_after_last_send a sent
  exact ⟨k,h,c,f⟩

theorem revision_mono (a : Nat → Action) (h : i ≤ j) :
    (run a i).view.revision ≤ (run a j).view.revision := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    simp only [run,step,change]
    cases a _ <;> simp [commit] <;> split <;> try simp
    split <;> simp

theorem socket_revision_order (a : Nat → Action) (earlier : i < j)
    (send₁ : a i = .send socket) (send₂ : a j = .send socket)
    (first : output (run a i) (a i) = some f) (second : output (run a j) (a j) = some g) :
    f.revision ≤ g.revision := by
  rw [send₁] at first
  rw [send₂] at second
  obtain ⟨k,hk,_,r,_⟩ := snapshot_after_last_send a first
  obtain ⟨l,_,_,s,since⟩ := snapshot_after_last_send a second
  have h : i < l := by
    apply Nat.lt_of_not_ge
    intro bad
    exact since i bad earlier send₁
  rw [← r,← s]
  exact revision_mono a (by omega)

/-- A ready edit commits its complete replacement on the very next application
turn, independently of readers blocked on input or writes stalled on any socket. -/
theorem edit_progress (ok : applyMutation s.view.widgets m = some ws) :
    (step s (.edit m)).view = {s.view with widgets := ws, revision := s.view.revision+1} ∧
    (step s (.edit m)).inFlight = s.inFlight := by simp [step,change,commit,queueAction,Delivery.step,ok]

theorem idle_poll (empty : s.view.queue.pending = []) (opened : s.view.queue.closed = false) :
    input s.view.queue = .idle ∧ step s (.poll t) = s := by
  cases s; simp_all [input,step,change,queueAction,Delivery.step]

theorem send_outside_view (s : State) (socket : Nat) : (step s (.send socket)).view = s.view := rfl

theorem close_twice (s : State) : step (step s .close) .close = step s .close := by
  cases s with | mk v f => cases v with | mk q ws r => cases q with | mk c p a d =>
    cases c <;> rfl

/-- A successful slider POST updates the widget and admits its event at the same cut. -/
theorem slider_commit {id val : Int} (opened : s.view.queue.closed = false)
    (valid : submit s.view.widgets (.change id val) = some ws) :
    (step s (.form (.change id val))).view.widgets = ws ∧
    (step s (.form (.change id val))).view.queue.pending =
      s.view.queue.pending ++ [⟨s.view.queue.accepted.length,.change id val⟩] := by
  simp [step,change,commit,queueAction,Delivery.step,valid,opened]

/-- Observable counterexample to atomicity across two separate setter calls. -/
def initialSlider : State := step {} (.edit (.add ⟨3,.slider 0 100,.struct [],true,75⟩))
def halfReset := step initialSlider (.edit (.value 3 50))
def capturedReset := step halfReset (.capture 0)
def completeReset := step capturedReset (.edit (.enable 3 false))
theorem setters_can_be_seen_separately :
    (completeReset.inFlight 0).map (fun f => f.widgets.map (fun w => (w.value,w.enabled))) =
      some [(50,true)] ∧
    completeReset.view.widgets.map (fun w => (w.value,w.enabled)) = [(50,false)] := by decide +kernel

end Cjr.Webview.Protocol

import EventDelivery

/-! A client loop with one consumer and a joining parent. Each accepted event
takes an arbitrary finite number of scheduled worker turns to handle. -/
namespace Cjr.Webview.Shutdown
open Concurrent Delivery

inductive Phase where
  | polling | handling (remaining : Nat) | returned
  deriving DecidableEq

structure Loop where
  queue : Queue
  worker : Phase := .polling
  joined : Bool := false

inductive Action where
  | work | join | offer (p : Payload) | close | idle
  deriving DecidableEq

def step (cost : Entry → Nat) (s : Loop) : Action → Loop
  | .work =>
    match s.worker with
    | .polling => match s.queue.pending with
      | [] => if s.queue.closed then {s with worker := .returned} else s
      | e :: _ => {s with queue := Delivery.step s.queue (.poll ⟨1⟩), worker := .handling (cost e)}
    | .handling 0 => {s with worker := .polling}
    | .handling (n+1) => {s with worker := .handling n}
    | .returned => s
  | .join => if s.worker = .returned then {s with joined := true} else s
  | .offer p => {s with queue := Delivery.step s.queue (.accept p)}
  | .close => {s with queue := Delivery.step s.queue .close}
  | .idle => s

/-- Remaining work counts every queued handler, its dequeue, the current
handler and the final poll. Costs have no uniform upper bound. -/
def remaining (cost : Entry → Nat) (s : Loop) : Nat :=
  let backlog := (s.queue.pending.map (fun e => cost e + 2)).sum
  match s.worker with
  | .returned => 0
  | .polling => backlog + 1
  | .handling n => backlog + 2 + n

private theorem countdown (cost : Entry → Nat) (closed : s.queue.closed = true) :
    (step cost s .work).queue.closed = true ∧
    (remaining cost (step cost s .work)) = (remaining cost s) - 1 := by
  cases ph : s.worker with
  | returned => simp [step,remaining,ph,closed]
  | handling n =>
    cases n <;> simp [step,remaining,ph,closed] <;> omega
  | polling =>
    cases q : s.queue.pending <;> simp [step,remaining,ph,q,closed,Delivery.step] <;> omega

private theorem other_turn (cost : Entry → Nat) (closed : s.queue.closed = true) (h : a ≠ .work) :
    (step cost s a).queue.closed = true ∧ remaining cost (step cost s a) = remaining cost s := by
  cases a <;> simp_all [step,Delivery.step,remaining]
  split <;> simp_all

private theorem returned_empty (cost : Entry → Nat) (closed : s.queue.closed = true)
    (ok : s.worker = .returned → s.queue.pending = []) (a : Action) :
    (step cost s a).worker = .returned → (step cost s a).queue.pending = [] := by
  cases a with
  | work =>
    cases ph : s.worker with
    | polling => cases q : s.queue.pending <;> simp [step,ph,q,closed]
    | handling n => cases n <;> simp [step,ph]
    | returned => simp [step,ph,ok ph]
  | join => simp [step]; split <;> exact ok
  | _ => simpa [step,Delivery.step,closed] using ok

def Fair (a : Nat → Action) := ∀ i, (∃ j ≥ i, a j = .work) ∧ (∃ k ≥ i, a k = .join)

/-- Arbitrarily many late submissions and idle turns can intervene. Once
closed, every fair loop drains its finite backlog, returns and joins. -/
theorem fair_shutdown (cost : Entry → Nat) (s : Nat → Loop) (a : Nat → Action)
    (law : ∀ n, s (n+1) = step cost (s n) (a n)) (fair : Fair a)
    (closed : (s i).queue.closed = true)
    (wellFormed : (s i).worker = .returned → (s i).queue.pending = []) :
    ∃ j ≥ i, (s j).queue.pending = [] ∧ (s j).worker = .returned ∧ (s j).joined = true := by
  have stays (j : Nat) (h : i ≤ j) : (s j).queue.closed = true := by
    induction h with
    | refl => exact closed
    | @step u _ ih =>
      rw [law]
      by_cases w : a u = .work
      · rw [w]; exact (countdown cost ih).1
      · exact (other_turn cost ih w).1
  have valid (j : Nat) (h : i ≤ j) : (s j).worker = .returned → (s j).queue.pending = [] := by
    induction h with
    | refl => exact wellFormed
    | step h ih => rw [law]; exact returned_empty cost (stays _ h) ih _
  let r := fun n => remaining cost (s n)
  have dec (u : Nat) (h : i ≤ u) : r (u+1) ≤ r u := by
    dsimp [r]; rw [law]
    by_cases w : a u = .work
    · rw [w,(countdown cost (stays _ h)).2]; omega
    · rw [(other_turn cost (stays _ h) w).2]; exact Nat.le_refl _
  have mono {u v : Nat} (hu : i ≤ u) (uv : u ≤ v) : r v ≤ r u := by
    induction uv with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans (dec _ (Nat.le_trans hu h)) ih
  have exhaust (n u : Nat) (hu : i ≤ u) (bound : r u ≤ n) : ∃ j ≥ u, r j = 0 := by
    induction n generalizing u with
    | zero => exact ⟨u,Nat.le_refl _,by omega⟩
    | succ n ih =>
      obtain ⟨v,hv,work⟩ := (fair u).1
      have noninc := mono hu hv
      have sub : r (v+1) = r v - 1 := by
        dsimp [r]; rw [law,work,(countdown cost (stays _ (by omega))).2]
      obtain ⟨j,hj,z⟩ := ih (v+1) (by omega) (by omega)
      exact ⟨j,by omega,z⟩
  obtain ⟨j,hj,z⟩ := exhaust (r i) i (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨k,hk,join⟩ := (fair j).2
  have zero : r k = 0 := Nat.eq_zero_of_le_zero (z ▸ mono hj hk)
  have ret : (s k).worker = .returned := by
    cases ph : (s k).worker <;> simp_all [r,remaining] <;> omega
  refine ⟨k+1,by omega,?_⟩
  rw [law,join]
  simp [step,ret,valid k (Nat.le_trans hj hk) ret]

end Cjr.Webview.Shutdown

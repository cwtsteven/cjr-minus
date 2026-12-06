import Host

/-! One view, starting at the acceptance boundary. Tickets and histories are
proof observations. Only the payload crosses the existing nextEvent ABI. -/
namespace Cjr.Webview.Delivery
open Concurrent

inductive Payload where
  | click (id : Int)
  | change (id value : Int)
  deriving DecidableEq, Repr

def Payload.input : Payload → Host.Input
  | .click id => .click id
  | .change id v => .change id v

structure Entry where
  ticket : Nat
  payload : Payload
  deriving DecidableEq, Repr

structure Queue where
  closed : Bool := false
  pending : List Entry := []
  accepted : List Entry := []
  delivered : List (ThreadId × Entry) := []

inductive Action where
  | accept (p : Payload)
  | poll (who : ThreadId)
  | close
  | idle
  deriving DecidableEq

def input (q : Queue) : Host.Input :=
  match q.pending with
  | e :: _ => e.payload.input
  | [] => if q.closed then .close else .idle

def step (q : Queue) : Action → Queue
  | .accept p =>
    if q.closed then q else
      let e := ⟨q.accepted.length,p⟩
      {q with pending := q.pending ++ [e], accepted := q.accepted ++ [e]}
  | .poll t =>
    match q.pending with
    | [] => q
    | e :: rest => {q with pending := rest, delivered := q.delivered ++ [(t,e)]}
  | .close => {q with closed := true}
  | .idle => q

/-- The observable receipt includes the identity of the successful consumer. -/
def receipt (q : Queue) : Action → Option (ThreadId × Entry)
  | .poll t => q.pending.head?.map (t, ·)
  | _ => none

theorem log_receipt (q : Queue) (a : Action) :
    (step q a).delivered = q.delivered ++ (receipt q a).toList := by
  cases a <;> cases h : q.pending <;> simp [step,receipt,h] <;> split <;> rfl

structure Valid (q : Queue) : Prop where
  fifo : q.delivered.map Prod.snd ++ q.pending = q.accepted
  tickets : q.accepted.map Entry.ticket = List.range q.accepted.length

theorem Valid.step_valid (h : Valid q) (a : Action) : Valid (step q a) := by
  cases a with
  | close | idle => exact ⟨h.fifo,h.tickets⟩
  | accept p =>
    simp only [step]; split
    · exact h
    · exact ⟨by simp [← List.append_assoc,h.fifo],by simp [h.tickets,List.range_succ]⟩
  | poll t =>
    cases eq : q.pending with
    | nil => simpa [step,eq] using h
    | cons e es =>
      exact ⟨by simpa [step,eq,List.append_assoc] using h.fifo,by simpa [step,eq] using h.tickets⟩

def run (actions : Nat → Action) : Nat → Queue
  | 0 => {}
  | n+1 => step (run actions n) (actions n)

theorem valid_run (a : Nat → Action) (n : Nat) : Valid (run a n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ih.step_valid _

/-- FIFO, conservation, and at-most-once across all consumers, at every cut. -/
theorem reliable (a : Nat → Action) (n : Nat) :
    let q := run a n
    q.delivered.map Prod.snd ++ q.pending = q.accepted ∧
    ((q.delivered.map Prod.snd ++ q.pending).map Entry.ticket).Nodup := by
  have h := valid_run a n
  exact ⟨h.fifo,by rw [h.fifo,h.tickets]; exact List.nodup_range⟩

theorem close_idempotent (q : Queue) : step (step q .close) .close = step q .close := rfl
theorem closed_rejects (h : q.closed = true) (p : Payload) : step q (.accept p) = q := by simp [step,h]
theorem closed_step (closed : q.closed = true) (a : Action) :
    (step q a).closed = true ∧ (step q a).accepted = q.accepted := by
  cases a <;> cases h : q.pending <;> simp [step,closed,h]

private theorem accepted_step (q : Queue) (a : Action) : q.accepted <+: (step q a).accepted := by
  cases a <;> cases h : q.pending <;> simp [step,h] <;> split <;> simp
private theorem delivered_step (q : Queue) (a : Action) : q.delivered <+: (step q a).delivered := by
  rw [log_receipt]; exact List.prefix_append ..

theorem accepted_mono (a : Nat → Action) {i j : Nat} (le : i ≤ j) :
    (run a i).accepted <+: (run a j).accepted := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (accepted_step _ _)

theorem delivered_mono (a : Nat → Action) {i j : Nat} (le : i ≤ j) :
    (run a i).delivered <+: (run a j).delivered := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (delivered_step _ _)

theorem closed_forever (a : Nat → Action) (closed : (run a i).closed = true) (le : i ≤ j) :
    (run a j).closed = true ∧ (run a j).accepted = (run a i).accepted := by
  induction le with
  | refl => exact ⟨closed,rfl⟩
  | step _ ih =>
    obtain ⟨hc,ha⟩ := closed_step ih.1 (a _)
    exact ⟨hc,ha.trans ih.2⟩

/-- Service opportunities recur, even on runs where every poll finds an empty queue. -/
def PollsRecur (a : Nat → Action) := ∀ i, ∃ j ≥ i, ∃ t, a j = .poll t

theorem eventually_served (fair : PollsRecur a) (i k : Nat) (admitted : k ≤ (run a i).accepted.length) :
    ∃ j ≥ i, k ≤ (run a j).delivered.length := by
  induction k with
  | zero => exact ⟨i,Nat.le_refl _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨j,hj,hk⟩ := ih (by omega)
    obtain ⟨s,hs,t,poll⟩ := fair j
    have ij := Nat.le_trans hj hs
    have hd := (delivered_mono a hs).length_le
    by_cases done : k+1 ≤ (run a s).delivered.length
    · exact ⟨s,ij,done⟩
    · have ha := (accepted_mono a ij).length_le
      have eq := congrArg List.length (valid_run a s).fifo
      simp only [List.length_append,List.length_map] at eq
      cases pending : (run a s).pending with
      | nil => rw [pending] at eq; simp at eq; omega
      | cons e es =>
        exact ⟨s+1,by omega,by simp [run,poll,step,pending]; omega⟩

/-- An accepted occurrence eventually appears at precisely its FIFO index,
with the same payload, even if later producers never stop. -/
theorem eventually_delivered {k : Nat} (fair : PollsRecur a) (atIndex : (run a i).accepted[k]? = some e) :
    ∃ j ≥ i, ((run a j).delivered.map Prod.snd)[k]? = some e := by
  have bound := (List.getElem?_eq_some_iff.mp atIndex).1
  obtain ⟨j,le,enough⟩ := eventually_served fair i (k+1) bound
  obtain ⟨tail,ext⟩ := accepted_mono a le
  have index : (run a j).accepted[k]? = some e := by
    rw [← ext,List.getElem?_append_left bound]; exact atIndex
  rw [← (valid_run a j).fifo,List.getElem?_append_left (by simpa using enough)] at index
  exact ⟨j,le,index⟩

theorem eventually_drained (fair : PollsRecur a) (hc : (run a i).closed = true) :
    ∃ j ≥ i, ∀ s ≥ j, (run a s).closed = true ∧ (run a s).pending = [] := by
  obtain ⟨j,le,enough⟩ := eventually_served fair i _ (Nat.le_refl _)
  refine ⟨j,le,?_⟩
  intro s sj
  obtain ⟨closed,same⟩ := closed_forever a hc (Nat.le_trans le sj)
  have mono := (delivered_mono a sj).length_le
  have lens := congrArg List.length (valid_run a s).fifo
  simp only [same,List.length_append,List.length_map] at lens
  exact ⟨closed,List.length_eq_zero_iff.mp (by omega)⟩

theorem waiter_observes_closure (fair : PollsRecur a) (hc : (run a i).closed = true)
    (retry : ∀ j ≥ i, ∃ s ≥ j, a s = .poll t) :
    ∃ s ≥ i, a s = .poll t ∧ input (run a s) = .close := by
  obtain ⟨j,le,drained⟩ := eventually_drained fair hc
  obtain ⟨s,sj,turn⟩ := retry j le
  obtain ⟨closed,empty⟩ := drained s sj
  exact ⟨s,Nat.le_trans le sj,turn,by simp [input,empty,closed]⟩

/-- A single waiter can receive an earlier event after close. Every subsequent
poll on the drained queue receives the closed result. -/
theorem last_event_then_closed (p : Payload) (t : ThreadId) :
    let q := step (step {} (.accept p)) .close
    input q = p.input ∧ input (step q (.poll t)) = .close := by
  exact ⟨rfl,rfl⟩

end Cjr.Webview.Delivery

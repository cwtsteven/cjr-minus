import ViewProtocol

namespace Cjr.Webview.Protocol
open Concurrent Delivery Host

/-- The original open semantics remembers the first closed reply for each handle.
The more detailed model must agree with every such observation. -/
structure Represents (s : Session) (id : Nat) (q : Queue) : Prop where
  allocated : id < s.next
  observed : id ∈ s.drained → q.closed = true ∧ q.pending = []

theorem newly_opened (s : Session) (fresh : s.next ∉ s.drained) :
    viewCall s .idle .openView [] = some (.handle s.next,{s with next := s.next+1}) ∧
    Represents {s with next := s.next+1} s.next {} :=
  ⟨rfl, Nat.lt_succ_self _,fun h => False.elim (fresh h)⟩

def afterPoll (s : Session) (id : Nat) (q : Queue) : Session :=
  if input q = .close then {s with drained := id :: s.drained} else s

theorem poll_abi {id : Nat} (rep : Represents s id q) :
    viewCall s (input q) .nextEvent [viewHandle id] =
      (input q).reply.map (fun r => (r,afterPoll s id q)) := by
  have allocated := rep.allocated
  by_cases old : id ∈ s.drained
  · obtain ⟨closed,empty⟩ := rep.observed old
    simp [viewCall,viewHandle,input,empty,closed,old,guard,allocated,afterPoll,Input.reply]
  · simp [viewCall,viewHandle,old,guard,allocated,afterPoll]
    cases input q <;> rfl

theorem poll_preserves {id : Nat} (rep : Represents s id q) (t : ThreadId) :
    Represents (afterPoll s id q) id (Delivery.step q (.poll t)) := by
  cases h : q.pending with
  | nil =>
    cases c : q.closed <;> simp [afterPoll,input,h,c,Delivery.step]
    · exact rep
    · exact ⟨rep.allocated,fun _ => ⟨c,h⟩⟩
  | cons e es =>
    have fresh : id ∉ s.drained := fun old => by have := (rep.observed old).2; simp_all
    cases p : e.payload <;> simp [afterPoll,input,h,p,Payload.input,Delivery.step]
    all_goals exact ⟨rep.allocated,fun hx => False.elim (fresh hx)⟩

/-- Closing and all browser actions preserve the relation even after the
older machine has permanently recorded a closed observation. -/
theorem nonpoll_preserves {id : Nat} (rep : Represents s id q) (a : Delivery.Action)
    (other : ∀ t, a ≠ .poll t) : Represents s id (Delivery.step q a) := by
  refine ⟨rep.allocated,?_⟩
  intro old
  obtain ⟨c,h⟩ := rep.observed old
  cases a with
  | poll t => exact False.elim (other t rfl)
  | _ => simp [Delivery.step,c,h]

def sessionAfter (s : Session) (id : Nat) (q : Queue) : Delivery.Action → Session
  | .poll _ => afterPoll s id q
  | _ => s

theorem step_represents {id : Nat} (rep : Represents s id v.queue) (a : Protocol.Action) :
    Represents (sessionAfter s id v.queue (queueAction v a)) id (change v a).queue := by
  change Represents _ _ (Delivery.step _ _)
  generalize queueAction v a = b
  cases b with
  | poll t => exact poll_preserves rep t
  | _ => apply nonpoll_preserves rep <;> simp

def Mutation.call (id : Nat) : Mutation → Op × List Val
  | .add w =>
    let base := [viewHandle id, .lit (.int w.id), w.caption]
    match w.kind with
    | .label => (.label,base)
    | .button => (.button,base)
    | .slider l h => (.slider,base ++ [.lit (.int l),.lit (.int h),.lit (.int w.value)])
  | .text i v => (.setText,[viewHandle id,.lit (.int i),v])
  | .enable i b => (.setEnabled,[viewHandle id,.lit (.int i),.lit (.bool b)])
  | .value i v => (.setValue,[viewHandle id,.lit (.int i),.lit (.int v)])

theorem edit_abi {id : Nat} (allocated : id < s.next) (m : Mutation) (i : Input) :
    viewCall s i (m.call id).1 (m.call id).2 = some (.unit,s) := by
  cases m with
  | add w => cases hk : w.kind <;> simp [Mutation.call,hk,viewCall,viewHandle,guard,allocated]
  | _ => simp [Mutation.call,viewCall,viewHandle,guard,allocated]

theorem close_abi {id : Nat} (allocated : id < s.next) (i : Input) :
    viewCall s i .closeView [viewHandle id] = some (.unit,s) := by
  simp [viewCall,viewHandle,guard,allocated]

/-- At a tagged invocation, ABI agreement gives an actual concurrent-machine
step, or an actual blocked step when the refined queue selects idle. -/
theorem invoke_abi (live : (mainResult m.world).isNone = true)
    (thread : m.world.threads.lookup tid = some t)
    (call : request t = .invoke tag args)
    (named : Op.names.find? (fun p => tag == "$webview:" ++ p.1) = some (name,op))
    (ordinaryView : op ≠ .utf8) :
    transition m tid i =
      (viewCall m.host i op args).map (fun (r,s) => ret m tid t r.expr s (.call op args i)) := by
  simp [transition,live,thread,call,named,dispatch,ordinaryView]
  cases viewCall m.host i op args <;> rfl

end Cjr.Webview.Protocol

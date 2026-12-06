import Webview
import Cjr.Concurrent.Semantics

/-! Open semantics for the webview ABI. Ordinary transitions (including the
allocator, exceptions, spawn, and get) are those of the concurrent CJR machine.
Host state is disjoint from CJR memory. Function tokens are reserved to the ABI. -/
namespace Cjr.Webview.Host
open Concurrent

inductive Op where
  | openView | closeView | label | button | slider | setText | setEnabled | setValue | nextEvent | utf8
  deriving DecidableEq, Repr, BEq

def Op.names : List (String × Op) :=
  [("uiOpen", .openView), ("uiClose", .closeView), ("uiLabel", .label), ("uiButton", .button),
   ("uiSlider", .slider), ("uiSetText", .setText), ("uiSetEnabled", .setEnabled),
   ("uiSetValue", .setValue), ("uiNextEvent", .nextEvent), ("uiUtf8", .utf8)]

-- Function values are distinguished by their (otherwise inert) free marker.
def token (n : String) : Val := .recE none none (.var ("$webview:" ++ n))

inductive Input where
  | idle | click (id : Int) | change (id value : Int) | close
  deriving Repr, DecidableEq

structure Session where
  next : Nat := 0
  -- Once a waiter has observed closure, later waits return closure too.
  drained : List Nat := []
  deriving Repr

-- Arithmetic enforces a scalar result: a raw pointer cannot be returned in a caption.
def copyExpr (p : Loc) (n : Nat) : Expr :=
  .struct [] ((List.range n).map fun (i : Nat) =>
    .binOp .plus (.load (.val (.lit (.ptr (p + i))))) (.val (.lit (.int 0))))

def viewHandle (n : Nat) : Val := .lit (.float n)

inductive Effect where
  | silent | call (op : Op) (args : List Val) (input : Input)
  deriving Repr

inductive Reply where
  | unit | handle (id : Nat) | event (kind id value : Int)

def Reply.expr : Reply → Expr
  | .unit => unitExpr
  | .handle n => .val (viewHandle n)
  | .event k i v => .val (.struct [.lit (.int k), .lit (.int i), .lit (.int v)])

def Input.reply : Input → Option Reply
  | .idle => none
  | .click id => some (.event 1 id 0)
  | .change id v => some (.event 2 id v)
  | .close => some (.event 0 0 0)

def viewCall (s : Session) (input : Input) (op : Op) (args : List Val) :
    Option (Reply × Session) := do
  match op, args with
  | .openView, [] => return (.handle s.next, {s with next := s.next+1})
  | _, .lit (.float id) :: rest =>
    guard (0 ≤ id ∧ id.toNat < s.next)
    match op, rest with
    | .nextEvent, [] =>
      let delivery := if id.toNat ∈ s.drained then Input.close else input
      let val ← delivery.reply
      return (val, if delivery = .close then {s with drained := id.toNat :: s.drained} else s)
    | .closeView, [] =>
      -- Accepted events can still drain after a close request. The environment
      -- selects their delivery and the first observation of closure.
      return (.unit,s)
    | .label, [_, _] | .button, [_, _] | .slider, [_, _, _, _, _]
    | .setText, [_, _] | .setValue, [_, _] | .setEnabled, [_, _] => return (.unit,s)
    | _, _ => none
  | _, _ => none

def dispatch (s : Session) (input : Input) (op : Op) (args : List Val) :
    Option (Expr × Session) := do
  if op = .utf8 then
    let [.lit (.ptr p), .lit (.int n)] := args | none
    guard (0 ≤ n)
    return (copyExpr p n.toNat, s)
  else
    let (reply,s') ← viewCall s input op args
    return (reply.expr,s')

structure Machine where
  world : World
  host : Session := {}
  deriving Repr

def initial (e : Expr) : Machine := ⟨start e stateInit, {}⟩

inductive Request where
  | resolve (name : String)
  | invoke (tag : String) (args : List Val)
  | ordinary

def request (t : Thread) : Request :=
  match t.status, t.control with
  | .running, .eval (.var name) => .resolve name
  | .running, .eval (.app (.val (.recE none none (.var tag))) (.val (.struct args))) => .invoke tag args
  | _, _ => .ordinary

def stepCore (m : Machine) (tid : ThreadId) : Option (Machine × Effect) := do
  let next ← Concurrent.step tid m.world
  return (⟨next,m.host⟩, .silent)

def ret (m : Machine) (tid : ThreadId) (t : Thread) (e : Expr) (s : Session) (a : Effect) :
    Machine × Effect := (⟨putThread m.world tid {t with control := .eval e}, s⟩, a)

/-- No monitor is consulted. In particular an unordered but valid read can step. -/
def transition (m : Machine) (tid : ThreadId) (input : Input) :
    Option (Machine × Effect) := do
  guard (mainResult m.world).isNone
  let t ← m.world.threads.lookup tid
  match request t with
  | .resolve name =>
    let _ ← Op.names.lookup name
    return ret m tid t (.val (token name)) m.host .silent
  | .invoke tag args =>
    match Op.names.find? (fun (n,_) => tag == "$webview:" ++ n) with
    | some (_,op) =>
      let (result, host) ← dispatch m.host input op args
      return ret m tid t result host (.call op args input)
    | none => stepCore m tid
  | .ordinary => stepCore m tid

/-- Every memory footprint, including each byte read in a host copy, is taken
from the ordinary machine at the current instruction. -/
def event (m : Machine) (tid : ThreadId) (index : Nat) : Option Race.Event := do
  let t ← m.world.threads.lookup tid
  eventFor m.world tid t index

end Cjr.Webview.Host

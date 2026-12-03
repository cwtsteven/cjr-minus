import Cjr.Concurrent.Race
import Cjr.Exceptions.Semantics

namespace Cjr.Concurrent.Race

/-- Locations are never recycled by the core allocator. An address therefore names
a unique lifetime on executions starting from a well-formed state. -/
def rawCells (base : Loc) (size : Nat) (kind : Kind) : List Access :=
  (List.range size).map (fun (i : Nat) => ⟨.raw (base + i), kind⟩)

/-- Footprints of fully evaluated operands; the evaluator handles decomposition
separately. A field update is a single source-level write. -/
def accesses (tid : ThreadId) (s : State) : Expr → List Access
  | .alloc (.val (.lit (.int n))) => rawCells s.next n.toNat .initialize
  | .free (.val (.lit (.ptr p))) => rawCells p ((s.blocks.lookup ⟨p⟩).getD 0) .deallocate
  | .load (.val (.lit (.ptr p))) => [⟨.raw p, .read⟩]
  | .store (.val (.lit (.ptr p))) (.val _) => [⟨.raw p, .write⟩]
  | .new vs [] => (List.range vs.length).map (fun i => ⟨.object ⟨s.next⟩ i, .initialize⟩)
  | .fieldLoad (.val (.lit (.obj o))) i => [⟨.object ⟨o⟩ i, .read⟩]
  | .fieldStore (.val (.lit (.obj o))) i (.val _) => [⟨.object ⟨o⟩ i, .write⟩]
  | .varBind _ (.val _) _ => [⟨.stack tid ⟨s.next⟩ none, .initialize⟩]
  | .pop slot (.val _) => [⟨.stack tid slot none, .deallocate⟩]
  | .stackLoad (.val (.lit (.stack p))) => [⟨.stack tid ⟨p⟩ none, .read⟩]
  | .stackAssign (.val (.lit (.stack p))) (.val _) => [⟨.stack tid ⟨p⟩ none, .write⟩]
  | .stackFieldStore (.val (.lit (.stack p))) i (.val _) => [⟨.stack tid ⟨p⟩ (some i), .write⟩]
  | _ => []

/-- A malformed or retired raw access has no ordinary step. Keep it schedulable
so it can receive a lifetime diagnostic even when another thread can run. -/
def invalidRaw (s : State) : Expr → Option (Loc × Kind)
  | .free (.val (.lit (.ptr p))) => if (s.blocks.lookup ⟨p⟩).isNone then some (p, .deallocate) else none
  | .load (.val (.lit (.ptr p))) => if (s.raw.lookup ⟨p⟩).isNone then some (p, .read) else none
  | .store (.val (.lit (.ptr p))) (.val _) => if (s.raw.lookup ⟨p⟩).isNone then some (p, .write) else none
  | _ => none

end Cjr.Concurrent.Race

import Cjr.Concurrent.Verification.Outcomes
namespace Cjr.Concurrent.Verification

/-- Put the local thread table back into a shared machine state. -/
def frameWorld (base : World) (ts : FMap ThreadId Thread) : World := {base with threads := ts}

theorem invalidAt (w : World) (k : ThreadId) (t : Thread) (found : w.threads.lookup k = some t)
    (valid : invalidLocal w t = none) : invalidAccess w k = none := by
  simpa [invalidAccess,found,invalidLocal] using valid

theorem stepAt (w : World) (k : ThreadId) (t : Thread) (n : Option World)
    (active : mainResult w = none) (found : w.threads.lookup k = some t)
    (adv : advance w k t = n) : step k w = n := by simp [step,active,found,adv]

def testThread (w : World) (k : ThreadId) := (invalidAccess w k).isSome || (step k w).isSome

theorem testAt (w : World) (k : ThreadId) (n : Option World)
    (valid : invalidAccess w k = none) (adv : step k w = n) : testThread w k = n.isSome := by
  simp [testThread,valid,adv]

theorem keepThread (w : World) (k : ThreadId) (ks yes : List ThreadId)
    (head : testThread w k = true) (tail : ks.filter (testThread w) = yes) :
    (k::ks).filter (testThread w) = k::yes := by simp [List.filter,head,tail]

theorem skipThread (w : World) (k : ThreadId) (ks yes : List ThreadId)
    (head : testThread w k = false) (tail : ks.filter (testThread w) = yes) :
    (k::ks).filter (testThread w) = yes := by simp [List.filter,head,tail]

/-- Reconstruct the scheduler's enabled list from the checked per-thread flags. -/
theorem enabledAt (w : World) (ks yes : List ThreadId) (active : mainResult w = none)
    (keys : w.threads.map Prod.fst = ks) (good : ks.filter (testThread w) = yes) : enabled w = yes := by
  simpa [enabled,active,keys,testThread] using good

end Cjr.Concurrent.Verification

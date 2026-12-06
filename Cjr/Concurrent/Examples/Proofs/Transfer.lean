import Cjr.Concurrent.Examples.Proofs.Transfer.Ordered
import Cjr.Concurrent.Examples.Proofs.Transfer.SourceFirst

namespace Cjr.Concurrent.Examples

/-- Both lock-order policies protect the balances for all input values. -/
theorem Transfer.accounts_raceFree (sourceFirst : Bool) (initialA initialB forward backward : Int) :
    RaceFree (Transfer.accounts sourceFirst initialA initialB forward backward) := by
  cases sourceFirst
  · exact Transfer.ordered_raceFree_forall initialA initialB forward backward
  · exact Transfer.sourceFirst_raceFree_forall initialA initialB forward backward

end Cjr.Concurrent.Examples

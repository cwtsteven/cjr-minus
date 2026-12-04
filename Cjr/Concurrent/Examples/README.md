# Concurrency examples

Run `lake exe test-threads` for the algorithms, witness schedules, and thread
examples. Run `lake exe test-races` for the memory and ordering examples.
In Lean, `import Cjr.Concurrent.Examples` loads the collection.

## Three litmus algorithms

- [Ticket dispenser](Tickets.lean). Two workers obtain tickets from a counter
  starting at zero. `Tickets.atomic` returns both tickets in worker order
  followed by the final counter, either `(0, 1, 2)` or `(1, 0, 2)`.
  In `Tickets.splitLock`, each worker can finish its locked read before either
  starts its locked write. Both get ticket zero and the counter ends at one.
  The monitor accepts this execution because every access holds the same mutex.
- [Two-slot parallel sum](ParallelSum.lean). Workers write 3 and 7 to separate
  fields. `ParallelSum.joined` gets both futures before summing the fields and
  returns 10. In `ParallelSum.earlyRead`, main reads the right field before
  getting its future. Even when that worker has finished, the monitor reports
  its write and main's read as a race.
- [Two-account transfer](Transfer.lean). Concurrent workers transfer 3 from A
  to B and 1 from B to A, starting at 10 each. `Transfer.ordered` acquires A's
  lock first in both workers and returns balances `(8, 12)`.
  `Transfer.sourceFirst` can deadlock when each worker acquires its source
  lock. The witness ends with main waiting on a future and both workers
  waiting for each other's locks.

[Witnesses.lean](Witnesses.lean) gives a reproducible schedule for each
variant. Each schedule runs designated threads to named events and passes
the resulting world and event history to the normal checked runner.
`test-threads` checks the safe programs under both main-first and round-robin
scheduling, then checks the specific results of the three witness schedules.

## Focused examples

- [Threads.lean](Threads.lean) includes nested spawn, repeated get, multiple
  waiters, early main exit, private stacks, and direct and transitive capture
  rejection. `mutexNested` tests reentrancy and `nonownerUnlock` tests
  unlocking another thread's mutex.
- [Shared recovery in Threads.lean](Threads.lean) combines a failing child,
  cleanup, scoped unlock, and observation of the original exception through
  its future. The parent reacquires the mutex and reads 42.
- [Memory.lean](Memory.lean) contains `freeRead`, where a sibling reads an
  interior cell of a concurrently freed block, and `failedGetRead`, where
  the parent reads after catching a failed get without a separate lock edge.
  Their expected verdicts are `raceError` and `unresolvedOrdering`.
- [Emission.lean](Emission.lean) contains the checked Cangjie emission examples,
  including nested futures, synchronized writers, and cleanup.

## Extracted Cangjie

The [native test report](../../../docs/conformance/concurrency-litmus.md) links the
[seven generated programs](../../../generated/cangjie/concurrency), observed
results, and commands to reproduce the tests. To extract one program, run
`lake exe cjr --emit litmus_tickets_atomic tickets_atomic.cj` from the repository root.

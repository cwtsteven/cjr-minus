# Native concurrency litmus tests

On 4 December 2026, Cangjie 1.0.5 (`cjnative`, `aarch64-apple-darwin`) compiled all seven programs extracted from the Lean examples. The three working algorithms passed 1,000 result checks each. Controlled native runs exposed the consequences of splitting a critical section, reading before a join, and reversing lock order.

[Generated Cangjie](../../generated/cangjie/concurrency) · [Lean examples and witness schedules](../../Cjr/Concurrent/Examples/README.md) · [Machine-readable results and source hashes](../../tests/conformance/cangjie-1.0.5/concurrency-litmus.json)

## Results

- **Ticket dispenser.** In 1,000 calls the [atomic version](../../generated/cangjie/concurrency/tickets_atomic.cj) always issued tickets 0 and 1 and finished with counter 2. Worker A obtained ticket 0 in 86 calls and worker B did so in 914. The [split-lock version](../../generated/cangjie/concurrency/tickets_split_lock.cj) also issued distinct tickets in all 1,000 ordinary calls. In the controlled run, a barrier placed immediately after each worker's locked read forced both workers to obtain ticket 0. The final counter was 1. The Lean witness produced the same triple `(0, 0, 1)` without a race diagnostic.
- **Two-slot sum.** The [joined version](../../generated/cangjie/concurrency/sum_joined.cj) returned 10 in all 1,000 calls. The unmodified [early-read version](../../generated/cangjie/concurrency/sum_early_read.cj) received a native compile check only. A separate native probe used a countdown gate to hold the right worker until main had read its slot. Main read the initial zero and the function returned 3. The gate orders those accesses in this probe. In the original term, Lean also ran a schedule in which the worker had already written 7 and main had yet to join it. The monitor identified the worker's write and main's read as a race on field 1.
- **Two-account transfer.** The [ordered version](../../generated/cangjie/concurrency/transfer_ordered.cj) returned balances `(8, 12)` in all 1,000 calls. For the [source-first version](../../generated/cangjie/concurrency/transfer_source_first.cj), all 12 ordinary calls completed with the same balances. The controlled native probe put a barrier inside each worker's first critical section. Both workers passed it and recorded which lock they held. Each worker's next operation required the lock held by its peer. The harness terminated the process after five seconds and checked for both ownership markers. The Lean witness independently checked both mutex owners, both mutex waits, and main's pending future wait.
- **Shared recovery.** The [recovery program](../../generated/cangjie/concurrency/shared_recovery.cj) returned 42 with one child-exception diagnostic. Its source hash matches the [earlier native observation](../../tests/conformance/cangjie-1.0.5/shared-recovery.json). The mutex orders the parent's read after the child's cleanup under either interpretation of failed-get ordering.

## How the observations were made

The harness re-emits each example through the checked Lean emitter, compares it byte for byte with the published source, and compiles that source. It runs six original entry points. For their value checks it replaces only `main`, calls the same generated `runCase`, and checks every returned field. Ticket and balance tuples are reported in worker and account order, respectively. The ordinary source-first transfer trials use separate processes with individual deadlines. Per-outcome frequencies, timeouts, and the controlled native observations are in the [results file](../../tests/conformance/cangjie-1.0.5/concurrency-litmus.json).

The three controlled probes add scheduling instructions to temporary copies of the emitted workers. Their results are recorded separately from the ordinary runs. The checked-in Cangjie files contain the original operations. The Lean checks use the unmodified terms and reproducible scheduler choices. The native probes supply implementation observations on this compiler and target. They do not establish frequencies on other runs or a language-wide memory-order guarantee.

The full repository check passed with Lean 4.24.0. The existing native suite also passed all 29 thread programs (including shared recovery) and all three expected mutable-capture rejections. [Native regression results](../../tests/conformance/cangjie-1.0.5/concurrency-regressions.json)

## Reproduce

Run from the repository root with Lean 4.24.0 and Cangjie 1.0.5. Set `CJC` to the compiler executable if it is outside the search path.

```sh
sh scripts/check.sh
lake exe cjr --emit litmus_tickets_atomic tickets_atomic.cj
python3 tests/native_litmus.py --rounds 1000 --report litmus-results.json
python3 tests/native_threads.py --report thread-results.json
```

The [native litmus harness](../../tests/native_litmus.py) defines the accepted results, deadlines, and scheduling probes. The [Lean thread tests](../../TestThreads.lean) check the safe outcomes and the exact failures under the witness schedules.

# Threads and futures in Cangjie 1.0.5

Stage 3 adds spawn, blocking and repeatable future reads, failed-future exception
propagation, main-thread exit, and capture validation. The Lean machine reuses
stage 2's exception handling and cleanup. Checked emission produces native
Cangjie 1.0.5 thread programs.

Stage 4 adds [reentrant mutexes](cangjie-1.0.5.md#stage-4-implementation). Stage 5 adds [prefix race detection](race-detection.md). The current interleaving runner
must not be used to claim defined Cangjie behavior for racing programs. The
version-matched normative memory-ordering gap G1 remains open, particularly for
ordinary shared-memory reads after a get that raises. The tests do not use such
reads to infer a guarantee.

## Commands and API

```sh
lake exe cjr --threads
lake exe cjr --emit thread_repeat_get /tmp/repeat-get.cj
lake exe test-threads
python3 tests/native_threads.py
sh scripts/check.sh
```

Import `Cjr` or `Cjr.Concurrent`. Construct `Expr.spawn body` for a no-parameter
child task and `Expr.get future` for its result. For example:

```lean
import Cjr
open Cjr

def twice : Expr := .letE (some "f") (.spawn (.val (.lit (.int 42))))
  (.binOp .plus (.get (.var "f")) (.get (.var "f")))

#eval Cjr.Concurrent.run 1000 twice
#eval Cjr.Cangjie.emit {main := twice}
```

`Concurrent.run` uses round robin. `Concurrent.runWith Concurrent.mainFirst` is
another reproducible policy; callers may supply their own `Scheduler`. A
scheduler selects an enabled ThreadId from the provided list. Selecting an
unavailable thread produces `invalidSchedule`, rather than silently changing the
choice. The language relation itself allows any enabled transition and makes no
fairness or global determinism promise. Testing two policies is not exhaustive
schedule exploration.

The concurrent runner returns `done`, `raised`, `deadlock`, `stuck`, `timeout`,
`invalidSchedule`, `invalidDeclarations`, or `invalidCapture`. The original core
and sequential exception runners remain separate compatible interfaces.

## World, ownership, and transitions

[Semantics.lean](../../Cjr/Concurrent/Semantics.lean) stores one shared State, a
thread table, a future table, a fresh thread counter, and abstract uncaught-child
failure events. Main has ThreadId 0; children receive fresh identities. Numeric
IDs are internal model identities, not promises about native thread numbering.

Each thread owns its control, continuation frames, stack and status. A local
exception-machine transition loads only that thread's stack, then saves its
updated stack separately. Shared `World.state.stack` remains empty. Raw/object
heaps, allocation freshness and the exception heap remain shared. No child is
created with a copy of the parent's stack or continuation.

The per-thread transitions are:

- **Local:** perform one stage-2 machine transition using the selected private
  stack and the current shared heaps.
- **Spawn:** check the runtime capture backstop and unused identities, create a
  running child and pending future, and return the handle to the parent.
- **Pending get:** retain the caller's continuation and mark only that caller
  waiting. Its operand has already been evaluated. Other enabled threads may run.
- **Ready get or wake:** resume the caller with the stored value or exception.
  The future table is unchanged. Multiple waiters and repeated reads use the same
  stored reference, including for exceptions and closures.
- **Publish:** after a child's body and cleanup finish, store Returned or Raised
  in its pending future and mark it finished. Ordinary child exceptions add one
  abstract failure event and do not terminate the program. Publication cannot
  overwrite a completed result.

Main's normal or exceptional completion ends the world immediately. No child
transition, implicit join, or synthesized child cleanup runs after that point.
Main's own pending finally frames must finish before it reaches terminal
completion. A child may have computed a result without publishing it yet when
main exits; get observes only publication.

The relation `Concurrent.Step` is stated through independent per-thread rules;
it does not invoke the executable concurrent step. `step tid world` advances a
chosen thread. `enabled` identifies possible choices. With no enabled choices,
well-formed pending waits are reported as deadlock; an invalid running term is
reported as stuck. A live computation exhausting its budget is timeout.

## Capture restrictions

[Captures.lean](../../Cjr/Concurrent/Captures.lean) validates source syntax before
substitution removes lexical binder information. It tracks mutable locals and
capture taint through closure definitions, aliases and recursive self references,
including closures in values, aggregates, handlers and finally bodies.

Direct or transitive capture of an outer mutable local is rejected. Child-local
mutable variables are allowed, as are immutable snapshots and immutable
references to shared heap objects. A snapshot such as `let copy = x` copies a
value; it does not inherit the mutability of the local binding `x`.

The runtime spawn rule also refuses bodies carrying concrete stack references
or runtime pop forms, including references inside substituted closures and
aggregates. A thread's primitive stack operations can access only its own stack.
These mechanisms prevent extending the lifetime of parent stack slots merely to
allow a spawn.

This is a fragment validator and runtime backstop, not a complete Cangjie type
or escape checker. Arbitrary untyped higher-order heap contents and unsupported
native signature/layout combinations can still be invalid programs; they do not
receive a type-safety or progress guarantee. Source captures produce
`invalidCapture` before execution. Malformed runtime terms that fail the
backstop are stuck, outside catchable language exceptions.

## Proof coverage

[Properties.lean](../../Cjr/Concurrent/Properties.lean) establishes:

- Each executable selected-thread step derives from the independent global rules.
- Completed normal and exceptional runs derive from global multi-step execution
  and agree with main's terminal result.
- A completed future entry is preserved by every subsequent global step and
  every finite execution, independent of scheduler choice.
- Blocking retains the caller's continuation and stack. Observation preserves
  the future table and propagates the same exception identity.
- Spawn creates an empty child stack and a pending future, requires a stack-free
  body and fresh identities, and advances the thread counter monotonically.
- Updating a local thread preserves every other thread record, including stacks.
- Stage-2 sequential transitions lift to global transitions while main is active.
- No global transition is possible after main completes, normally or exceptionally.

These are audited in [Audit.lean](../../Audit.lean). Only the existing standard
axioms `propext` and `Quot.sound` occur. No admitted result, project axiom or
additional classical-choice dependency is introduced. The work does not claim
fairness, deadlock freedom, a general typed-language progress theorem, or a
verified native compiler.

## Emission and native evidence

The emitter produces `spawn { => ... }` and native `.get()` calls. Substitution
and pointer restoration traverse both forms. Runtime future literals and obvious
literal non-future operands are rejected by checked emission. Basic payload
layout inference supports field access on objects returned by known futures;
existing metadata/type-inference limits remain.

The [Cangjie 1.0.5 closure guide](https://docs.cangjie-lang.cn/docs/1.0.5/dev-guide/source_zh_cn/function/closure.html)
and [1.0.5 std.sync overview](https://docs.cangjie-lang.cn/docs/1.0.5/libs/std/sync/sync_package_overview.html)
provide the version-matched capture and spawn context. Future behavior is also
checked against the official runtime's exact v1.0.5 tag,
`7cfb8a627ccbc5a7dacee022ada06d074375aaf2`, in `std/core/future.cj` and
`std/core/thread_common.cj`. Stage 1 recorded their
[source fingerprints](../../tests/conformance/cangjie-1.0.5/source-evidence.json).
The installed implementation uses the same completion path for a value and an
exception; this is implementation evidence, not a replacement for G1's missing
normative ordering statement.

The native comparison uses ordinary race-free successful-get communication and
exception identity, rather than racy experiments or timing assumptions. Each
failed child produces its default diagnostic once before get can observe its
completion. The model records that event without reproducing stack traces or
custom handlers, which remain excluded. Native IDs and scheduling order are not
compared.

## Acceptance checks

[TestThreads.lean](../../TestThreads.lean) checks sixteen normal programs under
both round-robin and main-first execution, plus exceptional main exit. Cases
include repeat reads, distinct future identities, multiple waiters, nested
spawning, independent workers, failed-future rethrows, child finally, private
stacks, immutable snapshots and closure aliases, returned closures and objects,
and strict get-operand evaluation.

Direct state checks verify a suspended caller while its child remains enabled,
blocked wait cycles, invalid handles, timeout, invalid scheduling, main exit with
pending children, main cleanup on throw, and inability to read another thread's
stack. Five original programs retain their result values and heaps; all sixteen
stage-2 exception programs retain their values. Rejection checks cover direct,
transitive, nested, recursive, and assignment captures and unsupported literals.

The native harness checks seventeen programs (sixteen normal and one exceptional
main) and three compiler capture rejections. Successful comparisons and source
fingerprints are recorded in [threads.json](../../tests/conformance/cangjie-1.0.5/threads.json).
The full repository check script also runs the thread acceptance suite and audits
its proofs alongside all existing checks.

All checks passed: seventeen native thread outcomes, three native capture
rejections, sixteen sequential exception comparisons, seventeen existing native
programs, and the complete Lean build/audit/regression script. The eight legacy
printer goldens remain unchanged. The recorded source fingerprints match the
current emitted files.

Stage 4 adds reentrant mutexes and synchronized cleanup. Stage 5 documents raw-memory diagnostics and keeps failed-get ordering unresolved.

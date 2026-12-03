# Cangjie 1.0.5 concurrency and exception contract

Stage 1 establishes the contract for the accepted concurrency milestone. Stage 2
implements the [sequential exception fragment](sequential-exceptions.md).
Stage 3 implements [threads and futures](threads-and-futures.md), with private
stacks, capture validation, blocking/repeatable get, exception propagation and
main exit. Stage 4 implements reentrant mutexes and synchronized cleanup.
Stage 5 implements [prefix race diagnostics](race-detection.md).

The target is **Cangjie 1.0.5, cjnative**. The native observations below were made
with `Cangjie Compiler: 1.0.5 (cjnative)`, target `aarch64-apple-darwin`, on
3 December 2026. They describe that implementation, not every conforming platform.

## Scope and evidence levels

The selected fragment includes spawn, repeatable blocking future reads,
reentrant mutexes, synchronized blocks, exceptions and unwinding, and terminal
race errors in Lean and the CJR runner. It excludes atomics, conditions,
cancellation, timers, try-with-resources, runtime `Error`, stack traces, custom
uncaught-exception handlers, and new return/break/continue expressions.

Each rule below distinguishes its evidence:

- **Manual 1.0.5:** a retrieved official versioned guide or library overview.
- **Source 1.0.5:** implementation evidence at the official runtime tag. This is
  not a normative language guarantee.
- **Probe 1.0.5:** a checked-in program compiled or run by the native harness.
- **Older specification:** formal text from 0.53.18, explicitly not a 1.0.5 rule.
- **CJR policy:** a chosen diagnostic, representation, or abstraction.
- **Gate:** unresolved evidence that must be addressed before the affected
  implementation or conformance theorem can be completed.

The compiler accepting a program does not establish that the program is permitted
by the manual. Observing a value does not establish a happens-before guarantee.

## Source register

- **E1:** [1.0.5 exception handling](https://docs.cangjie-lang.cn/docs/1.0.5/dev-guide/source_zh_cn/error_handle/handle.html),
  ordinary try expressions and catch patterns.
- **E2:** [1.0.5 closures](https://docs.cangjie-lang.cn/docs/1.0.5/dev-guide/source_zh_cn/function/closure.html),
  examples 4–6, including transitive capture restrictions.
- **E3:** [1.0.5 std.sync overview](https://docs.cangjie-lang.cn/docs/1.0.5/libs/std/sync/sync_package_overview.html),
  thread creation and synchronized block entry/exit.
- **O1:** [0.53.18 formal concurrency chapter](https://docs.cangjie-lang.cn/docs/0.53.18/Spec/source_zh_cn/Chapter_15_Concurrency%28zh%29.html),
  especially sections 15.4.1–15.4.2. Historical evidence only.
- **O2:** [0.53.18 formal exception chapter](https://docs.cangjie-lang.cn/docs/0.53.18/Spec/source_zh_cn/Chapter_12_Exceptions%28zh%29.html),
  sections 12.2.3–12.2.4. Historical evidence only.
- **O3:** [1.0.0 thread access guide](https://docs.cangjie-lang.cn/en/docs/1.0.0/user_manual/source_en/concurrency/use_thread.html).
  Supporting context only, not version-matched authority.
- **R1:** [official runtime repository at v1.0.5](https://gitcode.com/Cangjie/cangjie_runtime/tree/v1.0.5),
  commit `7cfb8a627ccbc5a7dacee022ada06d074375aaf2`. Relevant files are
  `stdlib/libs/std/core/future.cj`, `stdlib/libs/std/core/thread_common.cj`,
  `stdlib/libs/std/sync/mutex_cjnative.cj`, `runtime/src/Sync/Sync.cpp`, and
  `runtime/src/Sync/Sync.h`.

R1 was inspected locally. The checkout was four commits beyond the tag, but all
five listed files were checked byte for byte against `git show v1.0.5:<path>` and
matched. The installed compiler reports 1.0.5; source inspection does not prove
that the installed binaries were built byte for byte from that tag.

The source SHA-256 fingerprints are recorded in
[source-evidence.json](../../tests/conformance/cangjie-1.0.5/source-evidence.json).
Direct retrieval of the 1.0.5 concurrency guide and detailed Future/Mutex API
pages failed; their content is not inferred from the working overview pages.

## Rules and implementation correspondence

Names below describe semantic roles. Exceptions, threads, futures, synchronization and prefix race detection are implemented.
Thread, future, mutex, and exception references need distinct fresh identities.
Existing code locations are linked so later stages can implement each rule.

### EX1 — Exception types, construction, and throw

**Contract:** declared nominal exception types form an acyclic parent hierarchy
rooted at `Exception`. Construction produces an exception reference. Evaluate a
throw operand before transferring control. Preserve its identity during handling
and rethrow. User throw is restricted to the selected Exception fragment.

**Evidence:** E1 requires Exception operands; `catch_matching` and
`future_failure` observe reference identity. **Discrepancy D1:** the compiler
accepts throwing an existing `Error`; see the discrepancy section.

**Mapping:** extend values and expressions in [Syntax.lean](../../Cjr/Syntax.lean)
with exception references, construction and throw, and validated declaration
metadata in [Environment.lean](../../Cjr/Cangjie/Environment.lean). No general
class inheritance or full static type system is required. Checked emission must
reject unknown types, cycles, and out-of-fragment throw forms.

### EX2 — Ordered catch matching

**Contract:** select the first matching catch, using the declared subtype
relation. Support typed alternatives, typed catches without a binding, and a
wildcard. A wildcard matches Exception. The chosen catch binding denotes the
original exception. A throw in a catch body propagates outward, skipping sibling
catches.

**Evidence:** E1 supports ordered subtype/alternative/wildcard matching;
`catch_matching` and `catch_rethrow` check selection and outward propagation.

**Mapping:** ordered catch metadata and binder-aware substitution in Syntax;
handler frames in the exception evaluator. Validate the catch environment before
execution/emission. CJR `RaceError` is outside this hierarchy.

### EX3 — Finally and scoped cleanup

**Contract:** retain a pending normal value or exception while executing finally
exactly once. Its normal value is discarded. A newly thrown exception replaces
the pending completion. An exception raised by finally is not caught by catches
belonging to the same try expression. Ordinary evaluation contexts are discarded
on throw; registered cleanup frames still execute.

**Evidence:** E1 describes cleanup and try expression values; O2 gives the
precedence rule. `finally_completion` confirms replacement of both a pending
value and exception in the installed 1.0.5 compiler. This is
**implementation-supported**, pending gate G2 for normative precedence evidence.

**Mapping:** explicit completion/cleanup frames around
[HeadStep.lean](../../Cjr/HeadStep.lean) and
[Semantics.lean](../../Cjr/Semantics.lean). In particular, `pop` currently removes
a mutable slot only after normal completion; unwinding must remove it on throw
as well. No native probe establishes the internal Lean stack representation.
Prove cleanup correctness in stage 2. Return/break/continue remain excluded.

### TH1 — Spawn and captures

**Contract:** spawn creates an enabled child and returns its future without
executing the entire child atomically. Validate captures before substitution
removes binding provenance. Reject direct and transitive capture of an outer
mutable local. Allow immutable references to shared mutable objects; child-local
mutable variables are not outer captures.

**Evidence:** E3 supports spawn; E2 describes immutable object references and
mutable/transitive capture restrictions. `reject_mutable_capture`,
`reject_transitive_capture`, and `future_success` check representative cases.

**Mapping:** spawn expression, thread table, capture validation, and a global
transition relation. Preserve the existing sequential evaluator by embedding it,
with explicit local stack ownership and shared allocation freshness.

### TH2 — Futures, failure, and repeated get

**Contract:** get blocks its caller while pending. Completion publishes either a
value or an exception; get returns or raises that same result on repeated reads.
An ordinary failed child does not by itself terminate the process. An unhandled
main exception produces an exceptional program outcome after its cleanup.

**Evidence:** R1 `Future.execute` stores completion, handles an uncaught child
exception, and signals in finally; `Future.get` reads without consuming it. Its
default handler prints a diagnostic. `future_failure` checks two reads of the
same exception and one child diagnostic; `future_success` checks repeated
reference results and nested spawning. `uncaught_main` observes cleanup and exit
status 1. These are Source/Probe 1.0.5, with O3 as historical documentation.

**Mapping:** future states Pending/Returned/Raised, waiting-thread status, and an
exceptional main outcome. The CJR abstraction retains failure, but excludes
native diagnostic text and stack traces. It must not make race errors catchable.
Failed-get memory ordering is addressed separately in G1.

### TH3 — Main exit and scheduling

**Contract:** main completion terminates the program without joining outstanding
children. A blocked child does not force main to wait. Model each enabled step
individually; assume neither fairness nor a fixed OS thread mapping. Blocked,
stuck, deadlocked, and fuel-exhausted outcomes must remain distinguishable.

**Evidence:** `main_exit` returns while a child cannot acquire a lock held by main;
O3 states the older documented exit rule. This is Probe 1.0.5 plus older manual
evidence. It does not establish how arbitrary child cleanup behaves at process
shutdown. **CJR policy:** terminate the configuration at main completion; do not
synthesize additional child-finally transitions after process exit.

**Mapping:** global transitions and runner outcomes. A selected deterministic
scheduler is an execution strategy, not a proof of deterministic language results.

### SY1 — Reentrant mutexes

**Contract:** an unowned mutex can be acquired; an owner can acquire it again.
Competing threads block. Each owner unlock removes one acquisition; only final
release makes it available to competitors. Unlock without ownership raises
`IllegalSynchronizationStateException`.

**Evidence:** E3 identifies reentrant locking. R1 `Mutex.lock`, `unlock` and
`checkMutexStatus` supply implementation evidence. `mutex_unwind` checks a
competitor cannot acquire after only the inner nested block unwinds, can acquire
after final release, and illegal unlock is catchable.

**Mapping:** mutex owner/depth table, blocked thread status, and the built-in
synchronization exception. Runtime resource exhaustion during mutex creation is
outside the idealized successful-allocation model. The probe uses native
`tryLock` as test scaffolding; adding tryLock to CJR is not part of this milestone.

### SY2 — Synchronized and exception unwinding

**Contract:** acquire before the body, then register cleanup only after a
successful acquisition. On ordinary or exceptional exit, release exactly that
acquisition. Nested synchronized blocks remain reentrant. Finally blocks and
lock cleanup execute in their lexical nesting order.

**Evidence:** E3 guarantees automatic acquisition and release, including throw;
`mutex_unwind` checks both nesting and release before failed-future observation.
R1 confirms the lock operations and exception type. A manual early unlock may
make cleanup's unlock fail; this must follow normal exception precedence rather
than silently suppressing an illegal synchronization operation.

**Mapping:** a synchronized expression and lock cleanup frames. Failed lock
acquisition must not introduce a spurious unlock. Custom Lock implementations are
excluded; only the selected built-in mutex is supported.

### MM1 — Happens-before and race errors

**Historical specification:** O1 defines a race as cross-thread conflicting
accesses unordered by happens-before, distinguishes different object/struct
fields, and leaves racing behavior undefined. It supplies program order,
spawn, successful-get, synchronization-object, and transitive ordering rules.
It does not establish the current 1.0.5 normative contract (G1).

**CJR policy:** stop before a conflicting access changes memory and return a
terminal `RaceError`, identifying the cell, access kinds, threads and events.
Scheduler order is not a synchronization edge. Check the executed prefix;
program-wide race freedom still quantifies over possible executions. No native
race probe is used to infer defined behavior from an undefined case.

**Mapping:** memory events and ordering metadata around the global relation,
with detector correctness against a separately defined race predicate. Atomics
and detector bookkeeping do not create source-program synchronization edges.
The detector bounds judgments that depend on failed-get ordering as described in G1.

### MM2 — Memory coverage and lifetime

**CJR policy:** give object fields distinct cells and track raw/stack allocation
identity. Whole-aggregate accesses overlap the corresponding field accesses;
an interpreter's internal read to implement a field update is not an extra
source-level access. Initialization must be published through the relevant
ordering edge. Preserve allocation freshness from [State.lean](../../Cjr/State.lean).

**Mapping:** cover stackLoad/stackAssign/stackFieldStore, raw load/store/free and
allocation initialization, and fieldLoad/fieldStore/object initialization.
By-value struct operations and pointer arithmetic alone are not shared-memory
accesses. Existing objects have no free operation; raw blocks do.

**G3 is resolved** by the [stage 5 lifetime rules](race-detection.md). An
ordered use after free is invalid memory, not automatically a race. No current
source establishes a native Cangjie guarantee for CJR's untyped raw heap.

## Discrepancy and remaining gates

**D1 — Error throw disagreement, contained by scope.** E1 says user code cannot
throw Error. `throw_error_acceptance` nevertheless compiles a function throwing
an Error parameter. It deliberately does not construct Error: a failed
constructor lookup would not test throw legality. R1 also throws Error
internally. Follow the manual's Exception fragment, reject Error in CJR checked
emission, and report the compiler/manual mismatch. Supporting runtime Error
would require reopening scope; it is not a prerequisite for this milestone.

**G1 — Normative 1.0.5 memory ordering remains open.** A version-matched formal
memory chapter was not retrieved. In particular, O1 states ordering for a get
that returns successfully; it cannot justify ordering on a get that raises.
R1 signals completion in finally for both results, and Sync.cpp publishes and
observes the completion flag through atomic store/load (also sanitizer
release/acquire annotations). This supports a model where observing either
completion joins the child's history, but does not prove that 1.0.5 requires it.
Locate authoritative version-matched evidence, or explicitly approve and label
an implementation-specific diagnostic policy before finalizing this edge and
claiming conformance. Repeated visibility experiments cannot close this gate. Stage 5 leaves this edge unresolved and returns a distinct diagnostic when it changes the verdict.

**G2 — Finally precedence, resolved for the selected implementation contract.**
Stage 2 inspected the exact official v1.0.5 compiler tag's try/finally and throw
lowering and checked pending-value, pending-exception and sibling-catch cases
natively. A new finally throw targets the outer handler; pending completion is
resumed only after normal cleanup. See the [versioned compiler evidence and
limits](sequential-exceptions.md#cangjie-105-evidence-and-gate-g2). The result is
compiler-authoritative evidence for 1.0.5, not a claim that the previously missing
formal specification was retrieved or that compiler correctness was proved.

**G3 — Raw-memory lifetime diagnostics, resolved as CJR policy.** The [stage 5
report](race-detection.md) specifies overlap, retired allocations and invalid-access
precedence. The acceptance suite exercises both orderings of free and access.

## Native checks and recorded results

Run from the repository root:

```sh
python3 tests/native_conformance.py
python3 tests/native_conformance.py --report /tmp/cjr-conformance.json
```

Use `--only NAME` for one probe. Discovery and temporary macOS SDK compatibility
come from the existing native printer harness; `CJC`, `CANGJIE_HOME`, and `SDKROOT`
have the same meaning. Compiles and executions have time limits; timeout is a
failure, never evidence of deadlock or successful main exit.

All **11 probes passed** on the recorded compiler. Eight programs ran with
asserted output and exit status, two were rejected with specific capture
diagnostics, and the Error discrepancy was accepted at compile time. The
[observation report](../../tests/conformance/cangjie-1.0.5/observations.json)
records source fingerprints and outcomes. It is native evidence, not a claim
that CJR concurrency is already implemented or that all schedules were tested.

The Python harness passed syntax validation, report fingerprints match all eleven
fixtures, and `git diff --check` passed. The existing `sh scripts/check.sh` also
passed: the 93-job build, proof-assumption audit, printer goldens, linked-list,
iterator, mergesort, and cost checks. No Lean definitions were changed during
stage 1.

The previous Lean installation had been under `/private/tmp/cjr-elan`; its
executables were missing when the first check was attempted. Lean 4.24.0 and Lake
are now installed persistently under `~/.elan`, with shell startup configured to
find them. The project still uses its unchanged `lean-toolchain` pin.

Stages 1–7 are implemented. The [stage 7 verification guide](concurrency-verification.md) records the proof scope and runnable examples. [Stage 6](checked-emission.md) covers checked emission and native comparisons. G1 remains open for normative failed-get ordering.
The [stage-2 report](sequential-exceptions.md) and [stage-3 report](threads-and-futures.md)
record the exception and thread interfaces.

## Stage 4 implementation

In the Lean syntax, `mutexNew` creates a fresh shared mutex, `lockE m none`
locks it, `unlockE m` releases it and `lockE m (some body)` executes a synchronized
block. The evaluation context computes the receiver once. An available mutex
records its owner and the number of reentries beyond the first acquisition.
A contender suspends before entering the body. After final release a waiting
thread may retry, with no FIFO or fairness guarantee. Unrelated threads remain
eligible to run. Mutex and future waits participate in the same deadlock check.

Successful synchronized entry pushes one unlock onto the existing cleanup
stack. Both normal and exceptional completion run that unlock before resuming
the enclosing continuation or publishing a child result. An unlock without
ownership throws a fresh `IllegalSynchronizationStateException`. If a body
manually releases its last acquisition, an illegal unlock during cleanup replaces
the pending result under the ordinary finally rules.

[Ownership proofs](../../Cjr/Concurrent/Mutex.lean) establish reentrant depth
and the effect of a matching release. The [global proofs](../../Cjr/Concurrent/Properties.lean)
show that another thread's transition preserves a held lock's owner and exact
depth, and that synchronized cleanup consumes one guard for either completion.

Run `lake exe test-threads` to execute the examples under both schedulers,
including a mixed future/mutex deadlock after nested unwinding. Run
`lake exe cjr --emit thread_mutex_failed_child` to inspect the generated
failed-child example. The [native results](../../tests/conformance/cangjie-1.0.5/mutexes.json)
record the six emitted stage-4 cases checked with Cangjie 1.0.5. The separate
`mutex_unwind` probe also checks partial and final release using native tryLock.

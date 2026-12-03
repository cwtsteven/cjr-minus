# Cangjie 1.0.5 concurrency verification

## Shared recovery example

A child acquires a mutex, writes 40 to a shared object, and throws an exception
created by the parent. While still holding the mutex, its finally block adds
two. Unwinding releases the mutex before the child publishes its failed future.
The parent catches the same exception, reacquires the mutex, and reads 42. The
release/acquire pair orders the read even with failed-get ordering left open.

Run the example in Lean or emit its complete Cangjie source:

```sh
lake exe cjr --threads | grep '^shared_recovery:'
lake exe cjr --emit thread_shared_recovery
```

`TestThreads.lean` checks both schedulers, the field value, released mutex,
single recorded child failure, and exception identity in the published future.
The native harness compiles the original emitted program, runs it, and checks
its returned value and child diagnostic count in a separate observation run.
The [recorded native result](../../tests/conformance/cangjie-1.0.5/shared-recovery.json)
includes the compiler version and a fingerprint of the emitted source.

## Supported behavior and executable checks

- **Exceptions.** Construct a declared exception, throw it, catch by ordered type, alternatives or wildcard, rethrow, and run finally on return or throw. Run `lake exe cjr --exceptions` for `rethrow`, `sibling_catch` and `finally_throw`. `lake exe test-exceptions` also checks invalid declarations and stack cleanup.
- **Threads and futures.** Spawn an expression and get its result, repeatedly if needed. Pending get suspends the caller. Main completion ends the run. Run `lake exe cjr --threads` for `multiple_waiters`, `failed_repeat` and `main_exit`. `lake exe test-threads` checks unhandled main exceptions and rejection of direct and transitive mutable-local captures.
- **Synchronization.** Create a mutex, lock and unlock explicitly, or execute a synchronized block. Run `lake exe cjr --threads` for `mutex_nested`, `mutex_nonowner`, and `shared_recovery`. A single-held mutex and a future wait can form a deadlock. `lake exe test-threads` exercises that cycle, stuck invalid handles, fuel exhaustion and invalid scheduler selection.
- **Memory diagnostics.** Run `lake exe cjr --races` to see both conflicting writes and their thread and event identities. `lake exe test-races` exercises safe reads, locks, aliasing, conflicting free/access pairs, ordered invalid raw access, and a conflict whose verdict depends on a failed get.

The runner selects one enabled thread per transition. The default is round robin.
`runWith` also accepts a caller-supplied scheduler. The semantics assumes no
fairness. A completed run returns a value or an unhandled main exception.
Deadlock, stuck execution, timeout, invalid scheduler selection, rejected
captures or declarations, and terminal memory diagnostics have separate outcomes.

## Proved statements

- **Sequential conservativity.** When the sequential exception interpreter returns or raises and the source passes capture validation, the checked concurrent runner with the same fuel produces the same completion and final state, with the stack in the main thread. This holds for every scheduler that selects main when main is the only choice. The original core-step embedding uses ordinary exception frames and allows administrative steps. [Executable conservativity](../../Cjr/Concurrent/Sequential.lean) · [Core-step embedding](../../Cjr/Exceptions/Properties.lean)
- **Reachable identities and state.** The main thread stays present, thread and future identifiers remain below the next thread identifier, and every future names its existing producer. Mutex identifiers remain below the next mutex identifier. Consequently the next handles are fresh. Shared state carries no private stack. These statements are preserved by each independent transition and by arbitrary finite executions. [State invariants](../../Cjr/Concurrent/Invariants.lean)
- **Execution, cleanup and publication.** Accepted runner steps project to the independent transition relation. A completed future keeps its result across subsequent transitions. Synchronized entry installs one cleanup, and a different thread's step preserves the exact owner and nesting depth of a held lock. Deadlock and stuck results reach a world with no enabled thread and are distinguished by the blocked-thread predicate. [Concurrent proofs](../../Cjr/Concurrent/Properties.lean) · [Mutex proofs](../../Cjr/Concurrent/Mutex.lean)
- **Race checks.** Lean proves that backward reachability agrees with the inductive happens-before path relation. Each reported conflict identifies an actual witness. A terminal diagnosis leaves the pre-access world at the end of an accepted prefix. [Race proofs](../../Cjr/Concurrent/Race.lean) · [Diagnostic policy](race-detection.md)

## Reproducing acceptance

With Lean 4.24.0 and Cangjie 1.0.5 installed, run these commands from the
repository root. Set `CJC` to the compiler path if necessary.

```sh
sh scripts/check.sh
python3 tests/native_printer.py
python3 tests/native_exceptions.py
python3 tests/native_threads.py
python3 tests/native_conformance.py
```

The repository script builds Lean, checks proof assumptions, runs the legacy
printer goldens, linked-list, iterator, mergesort, sequential cost and voting
regressions, and exercises exceptions, threads and races. The library audit
checks the transitive axioms of all declarations in imported Cjr modules,
including private declarations. It fails on assumptions outside `propext`,
`Quot.sound` and `Classical.choice`, including admitted proofs.

The native checks target the installed 1.0.5 implementation. They compare
permitted outcomes for race-free programs. The emitter has executable
comparisons rather than a compiler-correctness theorem. Happens-before
diagnostics describe only the selected execution prefix. The normative
ordering of a failed get remains unresolved. Sequential cost bounds retain
their original meaning; concurrent cost bounds and exhaustive scheduling are
outside this milestone.

The stage 7 run passed the full repository check. The library audit covered
4,156 declarations and found only the three standard assumptions listed above.
Cangjie 1.0.5 on aarch64 macOS passed 29 thread programs and three capture
rejections, 16 exception programs, 17 existing emitted programs, and 11
versioned conformance probes. All eight legacy printer goldens matched.

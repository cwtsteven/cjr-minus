# Stage 6 · Checked emission and native comparisons

The checked emitter carries future payload types from function signatures, fields,
local bindings, nested spawns and gets, synchronized bodies, and compatible
conditional and catch results. For example, reading a field of the object returned
by two gets on a `Future<Future<ThreadBox>>` parameter emits its declared
`value` field. Local binders hide older layout, argument-pack, receiver, and
function-alias metadata for the same name.

Checked emission rejects known non-future get operands, non-mutex lock operands,
non-exception throw operands, runtime handles in source values, reserved
concurrency declaration names, and unsupported `Error` in field or signature
types. It checks that each `Future` type application has one payload. The
printer includes the synchronization import when a constructor, exception
reference, or signature needs it. General Cangjie type checking and inference
for unknown source types remain the native compiler's responsibility.

## Executable comparisons

Five [stage 6 examples](../../Cjr/Concurrent/Examples/Emission.lean) are available through
`lake exe cjr --emit thread_NAME`.

- `nested_future_parameter` passes a nested future across a typed function boundary and reads the resulting object's field.
- `future_in_field` reads a future and mutex from separate fields of the same object.
- `future_from_catch` observes a future returned by an exception handler after cleanup.
- `transformed_cleanup` restores a pointer binding inside a spawned synchronized block. Catch and finally write the same cell, and the parent reads 42 after a successful get.
- `serialized_writers` protects both writes with one mutex and joins the child before reading. Main-first and round-robin execution exhibit both permitted results, 1 and 2. Native execution may produce either.

The thread and exception harnesses first compile and run each emitted file with
its original entry point. For returning programs a second entry point observes
the same generated function. The thread harness checks its result against the
permitted set and verifies the expected number of native exception diagnostics.
The [recorded Cangjie 1.0.5 results](../../tests/conformance/cangjie-1.0.5/checked-emission.json)
include source hashes and the observed thread outcomes.

Run from the repository root with Lean 4.24.0 and Cangjie 1.0.5 available.
Set `CJC` to the compiler executable if it is outside the search path.

```sh
sh scripts/check.sh
python3 tests/native_threads.py
python3 tests/native_exceptions.py
python3 tests/native_printer.py
python3 tests/native_conformance.py
```

The suites cover 28 native thread programs, three rejected captures, 16
exception programs, 17 existing emitted programs and 11 versioned conformance
probes. The Lean suite also compares the eight legacy printer goldens. The
[race suite](race-detection.md) runs entirely in Lean, including cases that
depend on the unresolved ordering of a failed get.

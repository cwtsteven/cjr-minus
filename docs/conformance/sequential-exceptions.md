# Sequential exceptions and cleanup

Stage 2 implements the selected Cangjie 1.0.5 exception fragment in Lean and in
checked source emission. It includes nominal exception declarations, fresh
exception references, throw, ordered typed/alternative/wildcard catches, finally,
and scoped-stack cleanup during unwinding. Stage 3 now extends this machine with
[threads and futures](threads-and-futures.md). Mutexes and race diagnostics
remain later stages.

## Run and emit

```sh
lake exe cjr --exceptions
lake exe cjr --emit exception_nested_cleanup /tmp/nested-cleanup.cj
lake exe test-exceptions
python3 tests/native_exceptions.py
sh scripts/check.sh
```

`test-exceptions` writes sixteen checked programs and a result manifest under
`.lake/exception-output/`. The Python harness compiles the same function bodies
with a main that asserts the result already checked by Lean. It requires Cangjie
1.0.5 and reuses the native printer harness's toolchain discovery and temporary
SDK compatibility setup. `--report PATH` records successful comparisons and
source fingerprints.

## Lean interface

Import `Cjr` or `Cjr.Exceptions`. The source AST adds:

```lean
Expr.exceptionNew "MyException"
Expr.throwE operand
Expr.tryE body handlers cleanup
Catch.handler ["MyException"] (some "caught") handlerBody
```

An empty catch type list means the Exception wildcard. A missing catch binder
omits the binding; typed alternatives use a list of names. `cleanup : Option Expr`
is the optional finally body. A try needs a catch or a finally. Constructor and
catch types must be known; declaration cycles, duplicate names, unknown parents,
and attempts to declare `Exception` or `Error` are invalid.

Pass the same declaration list to `State.exceptionTypes` for evaluation and
`Cjr.Cangjie.Prog.exceptionTypes` for emission. For example:

```lean
import Cjr
open Cjr

def declarations : List ExceptionDecl := [⟨"MyException", "Exception"⟩]
def exampleBody : Expr := .tryE (.throwE (.exceptionNew "MyException"))
  [.handler ["MyException"] none (.val (.lit (.int 7)))] none
def exampleState : State := {stateInit with exceptionTypes := declarations}

#eval Cjr.Exceptions.run 100 exampleBody exampleState
#eval Cjr.Cangjie.emit {exceptionTypes := declarations, main := exampleBody}
```

Exception references use `ExceptionId` and a separate, monotonically advancing
counter in State. The heap records their dynamic exception type. Catching and
rethrowing preserve the reference, including when an immutable catch binding
escapes in a closure. `BinOp.refEq` compares exception references; ordinary `eq`
retains its existing integer-only semantics. Runtime reference literals cannot be
emitted as source constructors.

`Cjr.Exceptions.run` returns `done`, `raised`, `stuck`, `timeout`, or
`invalidDeclarations`. An unhandled exception is distinct from an invalid core
term. Existing invalid dereferences, division by zero, and malformed throw
operands remain stuck; this fragment does not turn them into native library
exceptions. Fuel counts machine transitions, including administrative frames,
and is not interchangeable with the original evaluator's fuel.

## Machine and cleanup

[Semantics.lean](../../Cjr/Exceptions/Semantics.lean) separates evaluation from
completion (`returned` or `raised`). Frames keep ordinary evaluation contexts,
pending throw operands, handlers, and cleanup. Their order is innermost first.

- Ordinary head reductions reuse the existing core rules. A completed operand
  resumes its context; an exception discards pending ordinary computation.
- An unwound `popCtx` erases its scoped stack binding. Other bindings remain.
- Handler selection substitutes the same reference into the first matching
  catch body. Only an ensure frame remains, so sibling handlers cannot intercept
  a new exception from that body.
- Finally runs once for the pending completion. Its normal value is discarded;
  a new exception replaces the pending value or exception. Its own throw is
  outside the catches of the associated try expression.
- Stuckness and exhausted fuel are execution diagnostics, not catchable
  exceptions. Runtime Error, return/break/continue, try-with-resources, custom
  uncaught handlers, messages and stack traces remain outside this fragment.

The existing `Cjr.step`, `Cjr.run`, contextual proofs, and sequential cost model
remain available. They do not interpret the new exception forms; callers use
`Cjr.Exceptions.run` for the extended language. This keeps old execution counts
and theorem statements intact.

## Proof coverage

[Properties.lean](../../Cjr/Exceptions/Properties.lean) proves:

- Every executable machine step has a derivation in the separately stated
  operational rules.
- Both normal and exceptional completed runs have multi-step derivations.
- Every original core step embeds into machine steps under the ordinary-frame
  projection (`legacy_step_simulates`). This is a one-step simulation, not a
  claim of identical administrative step counts or a fully verified compiler.
- An unwound local binding is absent, and finally resumes or replaces the exact
  pending completion as appropriate.
- A selected catch runs outside its sibling handlers, and the executable next
  configuration is unique.

The new theorems are included in [Audit.lean](../../Audit.lean). The audit uses
only `propext` and `Quot.sound`, with no admitted results, new axioms, or additional
classical-choice dependency. Kernel-reduced examples supplement the general
rules. Existing sequential proofs remain unchanged.

## Checked emission

The emitter generates a declared exception hierarchy, constructor calls, native
throw/try/catch/finally, and reference comparisons. Exception validation also
traverses closures, aggregate values, catches and finally bodies. It rejects
unknown types, malformed tries, invalid binders, hierarchy errors, layout/type
collisions, reserved exception-root shadowing, runtime references, literal throw
operands, and direct Error signatures. It remains a metadata/fragment check,
not a full Cangjie type checker. Existing caller-supplied native signature and
layout limitations still apply.

Substitution respects catch binders and the independent finally scope; pointer
restoration traverses all new branches. Checked emission prints zero-argument
closures as native zero-argument lambdas. Compatibility printing retains the
legacy formatting, including the eight upstream goldens.

## Cangjie 1.0.5 evidence and gate G2

The [1.0.5 exception guide](https://docs.cangjie-lang.cn/docs/1.0.5/dev-guide/source_zh_cn/error_handle/handle.html)
supplies the ordinary exception and catch rules. The guide does not explicitly
settle every finally replacement case. Stage 1 therefore retained G2 as a
prerequisite for the chosen precedence.

Stage 2 inspected the official compiler's **exact v1.0.5 tag**, commit
`dc1f7a85715ffaa0142b250a8f0c1b4e5f0dab52`, in
[the compiler repository](https://gitcode.com/Cangjie/cangjie_compiler/tree/v1.0.5):

- `TranslateTryExpr.cpp` separates pending normal/exceptional flows and translates
  finally outside the associated catch selection.
- `TranslateThrowExpr.cpp` sends a new throw to the active outer exception
  context and moves subsequent code to an unreachable block. Pending completion
  is resumed only when finally completes normally.

Both local files were checked byte for byte against that tag. Their hashes are in
[compiler-evidence.json](../../tests/conformance/cangjie-1.0.5/compiler-evidence.json).
Combined with native cases for pending values, pending exceptions, sibling
catches, and nested cleanup, this resolves G2 for the selected 1.0.5 implementation
contract. It does not imply a machine-checked compiler refinement or replace the
missing version-matched formal specification. The Error/manual disagreement
remains contained by the agreed exclusion of Error.

## Acceptance results

All sixteen emitted exception programs agree with native Cangjie 1.0.5. The
[comparison record](../../tests/conformance/cangjie-1.0.5/sequential-exceptions.json)
identifies the emitted sources and asserted native results.

Lean acceptance checks also cover all 29 ordinary evaluation contexts, both
normal and exceptional local cleanup, preservation of an unrelated stack
binding, reference identity, exception-hierarchy rejection, substitution and
pointer restoration, invalid-expression diagnostics, and timeout. Six existing
programs produce the same values and final heaps in both evaluators.

The complete repository checks pass, including the existing proof audit,
printer goldens, linked-list, iterator, mergesort and cost checks. All seventeen
existing native programs also compile and pass their result assertions. These
sequential results do not establish the later concurrency or race semantics.
G1 (concurrency memory ordering) and G3 (raw-memory lifetime diagnostic policy)
remain prerequisites for their later stages.

# Stage 5 race diagnostics

`lake exe cjr --races` runs a Lean example with two child threads writing the
same object field. It prints the cell and both event numbers, thread IDs and
access kinds. `lake exe test-races` exercises the acceptance cases. Intentional
races run only in Lean.

## What a verdict covers

The concurrent runner checks each attempted access against the accepted events
on the current scheduling prefix. Different threads conflict when their cells
overlap and at least one access writes, initializes or deallocates memory. The
runner returns the world immediately before the first terminal diagnostic.
Language exception handlers cannot intercept it. A different schedule can
exercise different accesses.

The reference graph includes program order within each thread, spawn to child,
final release to subsequent acquisition of the same mutex, and child publication
to successful observation of that future. Paths compose these edges transitively.
Failed acquisition, blocking, mere scheduling order and unrelated mutexes add
no cross-thread edge. Reentrant operations take place inside the same ownership
interval. Future publication happens after the child's own exception cleanup.

**Failed-get ordering remains unresolved (G1).** The v1.0.5 runtime evidence
shows a common completion signal. The available versioned sources do not settle
the normative ordering for a get that raises. The detector checks the two
interpretations as bounds. It continues when the prefix is safe without the
edge, reports a race when a conflict persists even with the edge, and returns
`unresolvedOrdering` when the verdict depends on the edge. Independent mutex
synchronization can therefore establish a definite result after a failed get.
The graph defines a CJR diagnostic policy. See the [source register and limits](cangjie-1.0.5.md#source-register).

## Memory coverage and invalid-access precedence (G3)

- Object identity and field number identify a cell. Object construction writes
  each initial field. A reference alias identifies the same cells.
- Each raw allocation writes its initialized cells. A free writes every cell
  of the block. Load and store identify cells by effective address, including
  interior pointers. The allocator advances monotonically and never reuses a
  freed address on well-formed executions. Freed extents remain in the trace.
- A later access to a retired cell, including a second free of its base, is
  checked for a race before being diagnosed as invalid. An ordered use after
  free yields `invalidMemory`. An address outside any lifetime or an interior
  free of a live block is immediately invalid. These rules describe CJR's raw
  heap.
- Stack cells include thread and fresh slot identity. Binding initializes a slot,
  normal and exceptional scope exit end its lifetime, and a whole-slot access
  overlaps all its fields. Distinct field writes are disjoint. By-value struct
  projections and pointer arithmetic perform no independent memory access.
  A field write contributes one source write. The interpreter's internal lookup
  to implement the update contributes no extra read.
- Handles, exception type records and scheduler bookkeeping are private machine
  metadata. A supplied initial heap is the starting snapshot. Its contents
  precede execution. A fresh diagnostic run begins with an empty event history.

## API and proofs

`Concurrent.run`, `runWith` and `runWorld` use the monitor. For manual scheduling,
start with an empty history and use `checkedStep`, carrying its returned world
and history together between steps. An error ends that execution. `step` and
`Step` remain the underlying unmonitored world transition and its independent
relation for projection proofs. Resuming a traced execution requires its history.

[Race.lean](../../Cjr/Concurrent/Race.lean) defines paths inductively and computes
reachability by scanning the trace backwards. Lean proves the computed result
equivalent to the path relation, proves conflict detection equivalent to the
prefix race predicate, and checks the actual witness returned by the detector.
[Properties.lean](../../Cjr/Concurrent/Properties.lean) proves the definite and
unresolved verdicts under the two orderings, projects accepted transitions to
ordinary steps, and shows that a terminal diagnostic follows an accepted prefix.
The reference implementation retains the full history. It provides neither
schedule exploration nor a program-wide race-freedom certificate.

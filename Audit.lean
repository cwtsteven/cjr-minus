import Cjr
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms Cjr.baseStep_deterministic
#print axioms Cjr.step_deterministic
#print axioms Cjr.decompose_fill
#print axioms Cjr.step_contextual
#print axioms Cjr.baseStep_nonvalue
#print axioms Cjr.decompose_fillItem
#print axioms Cjr.run_done_contextual
#print axioms Cjr.run_done_steps
#print axioms Cjr.stateInit_wf
#print axioms Cjr.stack_fresh
#print axioms Cjr.raw_fresh
#print axioms Cjr.block_fresh
#print axioms Cjr.obj_fresh
#print axioms Cjr.Examples.factorial_five

#print axioms Cjr.Cangjie.emit_metadata_checked

-- Compositional execution and linked-list proofs.
#print axioms Cjr.step_under
#print axioms Cjr.steps_run
#print axioms Cjr.evaluates_unique
#print axioms Cjr.LinkedList.represents_unique
#print axioms Cjr.LinkedList.node_extends
#print axioms Cjr.LinkedList.head_correct
#print axioms Cjr.LinkedList.tail_correct
#print axioms Cjr.LinkedList.isEmpty_correct
#print axioms Cjr.LinkedList.length_correct
#print axioms Cjr.LinkedList.append_correct
#print axioms Cjr.LinkedList.reverseAux_correct
#print axioms Cjr.LinkedList.reverse_correct
#print axioms Cjr.LinkedList.ofList_correct
#print axioms Cjr.LinkedList.consCall_correct
#print axioms Cjr.LinkedList.reverseCall_correct
#print axioms Cjr.LinkedList.models_append
#print axioms Cjr.LinkedList.models_reverse
#print axioms Cjr.LinkedList.append_empty_left
#print axioms Cjr.LinkedList.append_empty_right
#print axioms Cjr.LinkedList.append_associative
#print axioms Cjr.LinkedList.reverse_empty
#print axioms Cjr.LinkedList.reverse_involutive
#print axioms Cjr.LinkedList.reverse_append
#print axioms Cjr.LinkedList.reverse_cons
#print axioms Cjr.LinkedList.length_empty
#print axioms Cjr.LinkedList.length_cons
#print axioms Cjr.LinkedList.length_append
#print axioms Cjr.LinkedList.length_reverse
#print axioms Cjr.LinkedList.head_cons
#print axioms Cjr.LinkedList.tail_cons
#print axioms Cjr.LinkedList.models_terminate
#print axioms Cjr.LinkedList.models_all_results
#print axioms Cjr.LinkedList.models_no_stuck

-- Stateful iterator: real object-store steps, frames, traversal and exhaustion.
#print axioms Cjr.Evaluates.field_store
#print axioms Cjr.LinkedList.Iterator.Protected.advance
#print axioms Cjr.LinkedList.Iterator.created_rep
#print axioms Cjr.LinkedList.Iterator.advance_bounded
#print axioms Cjr.LinkedList.Iterator.create_correct
#print axioms Cjr.LinkedList.Iterator.next_some
#print axioms Cjr.LinkedList.Iterator.next_none
#print axioms Cjr.LinkedList.Iterator.exhausted_repeat
#print axioms Cjr.LinkedList.Iterator.iterate_correct
#print axioms Cjr.LinkedList.Iterator.iterate_exhausted
#print axioms Cjr.LinkedList.Iterator.next_terminates

-- Mathematical sorting and operational mergesort refinement.
#print axioms Cjr.LinkedList.MergeSort.deal_lengths
#print axioms Cjr.LinkedList.MergeSort.deal_smaller
#print axioms Cjr.LinkedList.MergeSort.deal_perm
#print axioms Cjr.LinkedList.MergeSort.merge_perm
#print axioms Cjr.LinkedList.MergeSort.merge_ordered
#print axioms Cjr.LinkedList.MergeSort.Sorting.count_eq
#print axioms Cjr.LinkedList.MergeSort.split_correct
#print axioms Cjr.LinkedList.MergeSort.merge_correct
#print axioms Cjr.LinkedList.MergeSort.sort_correct
#print axioms Cjr.LinkedList.MergeSort.sortExpr_correct
#print axioms Cjr.LinkedList.MergeSort.sort_all_results
#print axioms Cjr.LinkedList.MergeSort.sort_terminates
#print axioms Cjr.LinkedList.MergeSort.sort_no_stuck

-- Exact small-step accounting and logarithmic mergesort bounds.
#print axioms Cjr.exec_unique
#print axioms Cjr.Exec.run
#print axioms Cjr.LinkedList.MergeSort.sorted_spec
#print axioms Cjr.LinkedList.MergeSort.split_counted
#print axioms Cjr.LinkedList.MergeSort.merge_counted
#print axioms Cjr.LinkedList.MergeSort.sort_counted
#print axioms Cjr.LinkedList.MergeSort.ceilLog_le_iff
#print axioms Cjr.LinkedList.MergeSort.upper_height
#print axioms Cjr.LinkedList.MergeSort.lower_height
#print axioms Cjr.LinkedList.MergeSort.sortSteps_bounds
#print axioms Cjr.LinkedList.MergeSort.operational_bound
#print axioms Cjr.LinkedList.MergeSort.every_execution_bound
#print axioms Cjr.LinkedList.MergeSort.theta_n_log2
#print axioms Cjr.LinkedList.MergeSort.execution_theta
#print axioms Cjr.LinkedList.MergeSort.budget_suffices

-- Sequential exceptions: independent machine rules, cleanup, and core embedding.
#print axioms Cjr.Exceptions.select_first
#print axioms Cjr.Exceptions.select_skip
#print axioms Cjr.Exceptions.step_sound
#print axioms Cjr.Exceptions.runConfig_done
#print axioms Cjr.Exceptions.runConfig_raised
#print axioms Cjr.Exceptions.legacy_step_simulates
#print axioms Cjr.Exceptions.unwind_pop
#print axioms Cjr.Exceptions.unwound_slot_absent
#print axioms Cjr.Exceptions.finally_preserves_pending
#print axioms Cjr.Exceptions.finally_replaces_pending
#print axioms Cjr.Exceptions.selected_handler_skips_siblings
#print axioms Cjr.Exceptions.run_done
#print axioms Cjr.Exceptions.run_raised
#print axioms Cjr.Exceptions.step_functional

-- Threads and futures: independent global rules, blocking, publication and exit.
#print axioms Cjr.Concurrent.advance_sound
#print axioms Cjr.Concurrent.step_sound
#print axioms Cjr.Concurrent.main_exit
#print axioms Cjr.Concurrent.no_step_after_main_exit
#print axioms Cjr.Concurrent.spawn_child_stack_empty
#print axioms Cjr.Concurrent.spawn_future_pending
#print axioms Cjr.Concurrent.observe_preserves_future_table
#print axioms Cjr.Concurrent.block_preserves_continuation
#print axioms Cjr.Concurrent.observe_same_exception
#print axioms Cjr.Concurrent.local_keeps_other_stack
#print axioms Cjr.Concurrent.completed_future_stable
#print axioms Cjr.Concurrent.completed_future_stable_steps
#print axioms Cjr.Concurrent.runWorld_done
#print axioms Cjr.Concurrent.runWorld_raised
#print axioms Cjr.Concurrent.runWith_done
#print axioms Cjr.Concurrent.runWith_raised
#print axioms Cjr.Concurrent.sequential_step_lifts
#print axioms Cjr.Concurrent.next_thread_monotone
#print axioms Cjr.Concurrent.spawn_requires_safe_body

-- Ownership and nesting of a single reentrant mutex.
#print axioms Cjr.Concurrent.Mutex.release_after_acquire
#print axioms Cjr.Concurrent.Mutex.competitor_waits
#print axioms Cjr.Concurrent.Mutex.nonowner_release_fails
#print axioms Cjr.Concurrent.Mutex.unlocked_release_fails
#print axioms Cjr.Concurrent.Mutex.release_inner
#print axioms Cjr.Concurrent.Mutex.release_final
#print axioms Cjr.Concurrent.other_thread_preserves_lock
#print axioms Cjr.Concurrent.synchronized_registers_one_unlock
#print axioms Cjr.Concurrent.synchronized_cleanup

-- Stage 5 reference graph, witness correctness, and terminal prefix.
#print axioms Cjr.Concurrent.Race.reaches_correct
#print axioms Cjr.Concurrent.Race.detect_correct
#print axioms Cjr.Concurrent.Race.detect_witness
#print axioms Cjr.Concurrent.Race.HB.include_failed
#print axioms Cjr.Concurrent.verdict_race_iff
#print axioms Cjr.Concurrent.verdict_unresolved_iff
#print axioms Cjr.Concurrent.checkedStep_sound
#print axioms Cjr.Concurrent.runTrace_stops_before_error

-- Stage 7: whole sequential executions, reachable identities and private state.
#print axioms Cjr.Concurrent.sequential_done_embeds
#print axioms Cjr.Concurrent.sequential_raised_embeds
#print axioms Cjr.Concurrent.step_identityWF
#print axioms Cjr.Concurrent.reachable_identityWF
#print axioms Cjr.Concurrent.reachable_fresh
#print axioms Cjr.Concurrent.single_thread_no_diagnostic


#print axioms Cjr.Concurrent.runTrace_deadlock
#print axioms Cjr.Concurrent.runTrace_stuck

#print axioms Cjr.Concurrent.runWith_sequential_done
#print axioms Cjr.Concurrent.runWith_sequential_raised
#print axioms Cjr.Concurrent.run_sequential_done
#print axioms Cjr.Concurrent.run_sequential_raised

-- Universal race freedom and counterexamples on the checked concurrent machine.
#print axioms Cjr.Concurrent.Verification.region_safe
#print axioms Cjr.Concurrent.Examples.RaceFree.orders_conflicts
#print axioms Cjr.Concurrent.Examples.Tickets.atomic_raceFree_forall
#print axioms Cjr.Concurrent.Examples.Tickets.splitLock_raceFree_forall
#print axioms Cjr.Concurrent.Examples.ParallelSum.joined_raceFree_forall
#print axioms Cjr.Concurrent.Examples.earlyRead_mainFirst_race
#print axioms Cjr.Concurrent.Examples.Transfer.ordered_raceFree_forall
#print axioms Cjr.Concurrent.Examples.Transfer.sourceFirst_raceFree_forall
#print axioms Cjr.Concurrent.Examples.sharedRecovery_raceFree_forall
#print axioms Cjr.Concurrent.Examples.registered_threads_raceFree
#print axioms Cjr.Concurrent.Emission.registered_emissions_raceFree
#print axioms Cjr.Concurrent.Examples.freeRead_not_raceFree
#print axioms Cjr.Concurrent.Examples.racingWrites_not_raceFree
#print axioms Cjr.Concurrent.Examples.failedGetRead_unresolved

-- Observable results of the concurrent examples, over all legal schedules.
#print axioms Cjr.Concurrent.Verification.runWithSeries_constant
#print axioms Cjr.Concurrent.Examples.realizes_thread_choices
#print axioms Cjr.Concurrent.Verification.deterministic_of_single
#print axioms Cjr.Concurrent.Verification.allChoices
#print axioms Cjr.Concurrent.Verification.finite_invariant
#print axioms Cjr.Concurrent.Examples.Tickets.happens_iff
#print axioms Cjr.Concurrent.Examples.Tickets.deterministic_iff
#print axioms Cjr.Concurrent.Examples.Tickets.final_counter_deterministic_iff
#print axioms Cjr.Concurrent.Examples.Transfer.happens_iff
#print axioms Cjr.Concurrent.Examples.Transfer.ordered_deterministic
#print axioms Cjr.Concurrent.Examples.Transfer.sourceFirst_nondeterministic
#print axioms Cjr.Concurrent.Examples.ParallelSum.joined_outcomes
#print axioms Cjr.Concurrent.Examples.ParallelSum.earlyRead_outcomes
#print axioms Cjr.Concurrent.Examples.earlyRead_report_order
#print axioms Cjr.Concurrent.Examples.recovery_deterministic
#print axioms Cjr.Concurrent.Examples.registered_thread_results
#print axioms Cjr.Concurrent.Examples.mainExit_timeout

-- Include private and generated declarations from the library's modules.
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut roots := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`Cjr).isPrefixOf modules[idx.toNat]! then
        roots := roots.push name
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let unexpected := result.axioms.filter (fun a => !#[``propext, ``Quot.sound, ``Classical.choice].contains a)
  unless unexpected.isEmpty do
    throwError "Unexpected proof assumptions in Cjr: {unexpected}"
  logInfo m!"Audited {roots.size} Cjr declarations. Assumptions: {result.axioms}"

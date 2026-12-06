import HostClean

namespace Cjr.Webview
open Concurrent

/-- Every finite schedule prefix under the caller's ownership and ordering
contract passes both policies of the repository's race detector. -/
theorem api_raceFree {source : Linked.Source program} (run : Linked.Prefix source m)
    (caller : Separation.CallerContract m.memory) (last : m.memory.history = e :: past) :
    verdict past e = none := Separation.verdict_none (Linked.memory_reach run) caller last

/-- Concurrent literal calls have disjoint whole blocks, regardless of which
store, read, or cleanup instruction each thread will perform next. -/
theorem simultaneous_captions_disjoint (run : Linked.Prefix source m) (different : t ≠ u)
    (left : m.memory.active t = some c) (right : m.memory.active u = some d) :
    ∀ q, c.block.contains q → ¬d.block.contains q := by
  have inv := Separation.invariant (Linked.memory_reach run)
  obtain ⟨hc,ownerC,_⟩ := inv.cursor _ _ left
  obtain ⟨hd,ownerD,_⟩ := inv.cursor _ _ right
  exact inv.disjoint _ hc _ hd (fun eq =>
    different (ownerC.symm.trans ((congrArg Separation.Block.owner eq).trans ownerD)))

private theorem integers (bs : List Int) :
    Shell.values (bs.map fun b => .lit (.int b)) = true := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem initial_ok (he : Shell.expr body) : Shell.WorldOK (Host.initial body).world := by
  constructor
  · intro t u h
    change (if t = ⟨0⟩ then some _ else none) = some u at h
    split at h <;> cases h
    exact ⟨he,rfl,by intro k v hv; cases hv⟩
  · intro f u h; cases h

private def StackEvents (s : Separation.State) :=
  ∀ e ∈ s.externalEvents, ∀ a ∈ e.accesses, Shell.Own e.thread a

theorem shell_invariant (run : Linked.Prefix source m) (clean : Shell.expr source.body) :
    Shell.WorldOK m.core.world ∧ StackEvents m.memory := by
  induction run with
  | init => exact ⟨initial_ok clean,by intro e he; cases he⟩
  | step _ one ih =>
    obtain ⟨good,events⟩ := ih
    cases one with
    | enter _ _ _ _ _ _ run =>
      simp only [Linked.beginLiteral,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
      obtain ⟨⟨_,_⟩,_,rfl⟩ := run
      exact ⟨⟨good.threads,good.futures⟩,events⟩
    | byte lookup _ _ _ run =>
      simp only [Linked.byteStep,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
      obtain ⟨⟨_,_⟩,_,bytes,_,rfl⟩ := run
      refine ⟨?_,events⟩
      dsimp only
      split
      · exact Shell.put_ok ⟨good.threads,good.futures⟩ ⟨integers _,(good.threads _ _ lookup).2⟩
      · exact ⟨good.threads,good.futures⟩
    | @core _ m tid i _ run =>
      simp only [Linked.ordinary,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
      obtain ⟨⟨_,_⟩,step,rfl⟩ := run
      refine ⟨Shell.host_ok step good,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | old
      · dsimp only [Separation.event]
        generalize h : Host.event _ _ _ = ev
        cases ev with
        | none => simp
        | some ev => exact Shell.event_own good h
      · exact events e old

theorem controls_caller (run : Linked.Prefix Linked.fixtureSource m) : Separation.CallerContract m.memory := by
  have stack := (shell_invariant run (by decide +kernel)).2
  constructor
  · intro e he a ha b _ q eq
    obtain ⟨k,i,h⟩ := stack e he a ha
    rw [h] at eq; cases eq
  · intro p hp e he _ ne a ha b hb conflict
    obtain ⟨k,i,h⟩ := stack p hp a ha
    obtain ⟨l,j,g⟩ := stack e he b hb
    simp [Race.conflicts,Race.overlaps,h,g] at conflict
    have same {x y : ThreadId} (h : (x == y) = true) : x = y := by
      cases x; cases y; congr 1; exact of_decide_eq_true h
    exact False.elim (ne (same conflict.1.1.1))

/-- The source index is the existing, emitted controls program. The fixture
discharges every caller obligation for both the main task and the worker. -/
theorem controls_raceFree (run : @Linked.Prefix Controls.program.main Linked.fixtureSource m)
    (last : m.memory.history = e :: past) : verdict past e = none :=
  api_raceFree run (controls_caller run) last

end Cjr.Webview

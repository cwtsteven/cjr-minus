import Lifetime
namespace Cjr.Webview
open Concurrent

inductive RawChange : Expr → State → State → Prop where
  | keep (h : Shell.HeapFrame s z) : RawChange e s z
  | alloc (h : n > 0) : RawChange (.alloc (.val (.lit (.int n)))) s
      {s with raw := (initCells s.next n.toNat).union s.raw,
              blocks := s.blocks.insert ⟨s.next⟩ n.toNat, next := s.next+n}
  | store (hv : s.raw.lookup ⟨p⟩ = some old) : RawChange (.store (.val (.lit (.ptr p))) (.val v)) s
      {s with raw := s.raw.insert ⟨p⟩ v}
  | free (hv : s.blocks.lookup ⟨p⟩ = some n) : RawChange (.free (.val (.lit (.ptr p)))) s
      {s with raw := freeCells p n s.raw, blocks := s.blocks.erase ⟨p⟩}

local macro "operand " arg:term " at " step:ident : tactic =>
  `(tactic| cases ($arg) <;> try (change none = some _ at $(⟨step.raw⟩); contradiction))

local macro "head_keep " step:ident : tactic =>
  `(tactic| (change some (_,_) = some (_,_) at $(⟨step.raw⟩); injection $step with pair; cases pair;
             exact .keep ⟨rfl,rfl,by first | exact Int.le_refl _ | exact Int.le_add_of_nonneg_right (by decide)⟩))

set_option maxHeartbeats 2000000 in
theorem head_change (h : baseStep e s = some (r,z)) : RawChange e s z := by
  cases e <;> try (change none = some _ at h; contradiction)
  case recE => head_keep h
  case app f a => operand f at h; rename_i v; operand v at h; operand a at h; head_keep h
  case letE x a b | varBind x a b => operand a at h; head_keep h
  case pop l a => operand a at h; head_keep h
  case ifE c a b =>
    operand c at h; rename_i v; operand v at h; rename_i l; operand l at h; rename_i flag
    cases flag <;> head_keep h
  case whileE => head_keep h
  case seq a b => operand a at h; head_keep h
  case stackLoad a | load a | fieldLoad a _ =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .keep ⟨rfl,rfl,Int.le_refl _⟩
  case binOp op a b =>
    operand a at h; operand b at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .keep ⟨rfl,rfl,Int.le_refl _⟩
  case structLoad a i =>
    operand a at h; rename_i v; operand v at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .keep ⟨rfl,rfl,Int.le_refl _⟩
  case stackAssign a b | fieldStore a _ b =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h; operand b at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .keep ⟨rfl,rfl,Int.le_refl _⟩
  case stackFieldStore a i b =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h; operand b at h
    obtain ⟨v,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases v <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq; exact .keep ⟨rfl,rfl,Int.le_refl _⟩
  case offset a b =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h
    operand b at h; rename_i v; operand v at h; rename_i l; operand l at h
    head_keep h
  case struct vs es | new vs es =>
    cases es with
    | nil => head_keep h
    | cons a as => operand a at h; head_keep h
  case store a b =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h; operand b at h
    obtain ⟨_,hv,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .store hv
  case free a =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h
    obtain ⟨_,hv,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq; exact .free hv
  case alloc a =>
    operand a at h; rename_i v; operand v at h; rename_i l; operand l at h; rename_i n
    change (if n > 0 then some (_,_) else none) = _ at h
    split at h <;> cases h
    exact .alloc (by assumption)


def Avoids (b : Separation.Block) (xs : List Race.Access) : Prop :=
  ∀ a ∈ xs, ∀ q, a.cell = .raw q → ¬b.contains q

structure FootprintFrame (s z : State) (xs : List Race.Access) : Prop where
  next : s.next ≤ z.next
  preserves : ∀ b, b.base + capacity b.caption ≤ s.next → Avoids b xs → Live b s → Live b z

private theorem frame_of_keep (f : Shell.HeapFrame s z) : FootprintFrame s z xs :=
  ⟨f.next,fun _ _ _ live => ⟨f.blocks ▸ live.size, fun q h => f.raw ▸ live.bytes q h⟩⟩

theorem rawCell_mem {p q : Loc} (inside : p ≤ q ∧ q < p+(n:Nat)) :
    (⟨.raw q,k⟩ : Race.Access) ∈ Race.rawCells p n k := by
  have difference : 0 ≤ q-p := by simp_all only [Loc]; omega
  apply List.mem_map.mpr
  refine ⟨(q-p).toNat,List.mem_range.mpr ?_,?_⟩
  · simp only [Loc] at *; omega
  · simp [Int.toNat_of_nonneg difference]; simp only [Loc] at *; omega

theorem head_frame (h : baseStep e s = some (r,z)) : FootprintFrame s z (Race.accesses tid s e) := by
  cases head_change h with
  | keep f => exact frame_of_keep f
  | alloc pos =>
    rename_i n
    constructor
    · exact Int.le_add_of_nonneg_right (Int.le_of_lt pos)
    · intro b below _ live
      have keep := old_live (n := n.toNat) live below
      exact ⟨keep.size,keep.bytes⟩
  | @store s p old v hv =>
    refine ⟨Int.le_refl _,?_⟩
    intro b _ avoid live
    have outside := avoid _ (.head _) p rfl
    refine ⟨live.size,?_⟩
    intro q inside
    obtain ⟨n,hv,lo,hi⟩ := live.bytes q inside
    exact ⟨n,by rw [FMap.lookup_insert_ne _ _ _ _ (by intro eq; have E : q = p := congrArg RawId.loc eq; exact outside (E ▸ inside)),hv],lo,hi⟩
  | @free n p _ hv =>
    refine ⟨Int.le_refl _,?_⟩
    intro b _ avoid live
    have out : ∀ q, b.contains q → ¬(p ≤ q ∧ q < p+n) := by
      intro q inside span
      apply avoid ⟨.raw q,.deallocate⟩ _ q rfl inside
      simpa only [Race.accesses,hv,Option.getD_some] using rawCell_mem span
    have self : b.contains b.base := by unfold Separation.Block.contains capacity; simp only [Loc] at *; omega
    have diff : b.base ≠ p := by
      intro eq; subst p
      have sizes := hv.symm.trans live.size
      injection sizes with sizes
      apply out _ self
      simpa only [sizes] using self
    refine ⟨?_,?_⟩
    · rw [FMap.lookup_erase_ne _ _ _ (by simpa using diff)]; exact live.size
    · intro q inside
      obtain ⟨v,h,lo,hi⟩ := live.bytes q inside
      exact ⟨v,by rw [free_outside _ _ _ _ (out _ inside),h],lo,hi⟩

private theorem local_change (step : Exceptions.Step a z) :
    Shell.HeapFrame a.state z.state ∨
    ∃ e, a.control = .eval e ∧ FootprintFrame a.state z.state (Race.accesses tid a.state e) := by
  cases step with
  | core h => exact .inr ⟨_,rfl,head_frame h⟩
  | unwind => cases ‹CtxItem› <;> exact .inl ⟨rfl,rfl,Int.le_refl _⟩
  | tryReturn | uncaught | ensure => cases ‹Option Expr› <;> exact .inl ⟨rfl,rfl,Int.le_refl _⟩
  | _ => exact .inl ⟨rfl,rfl,Int.le_refl _⟩

private theorem different_stack (s : State) (stack : FMap StackId Val) (e : Expr) :
    Race.accesses tid {s with stack := stack} e = Race.accesses tid s e := by
  unfold Race.accesses; split <;> rfl

private theorem reports (running : t.status = .running) (control : t.control = .eval e)
    (mem : a ∈ Race.accesses tid w.state e) :
    ∃ ev, eventFor w tid t ix = some ev ∧ a ∈ ev.accesses := by
  rcases t with ⟨ctrl,frames,stack,status⟩
  dsimp at running control; subst status ctrl
  unfold eventFor
  split <;> simp_all only [Exceptions.Control.eval.injEq]
  all_goals try (subst e)
  all_goals try (simp_all [Race.accesses]; done)
  all_goals try exact ⟨_,rfl,mem⟩
  have nonempty {A : Type} {a : A} {xs : List A} (h : a ∈ xs) : xs.isEmpty = false := by
    cases xs <;> simp_all
  simp only [nonempty mem, Bool.false_eq_true, if_false]
  exact ⟨_,rfl,mem⟩

private theorem frame_event (one : ThreadStep w tid t z) :
    FootprintFrame w.state z.state ((eventFor w tid t ix).map Race.Event.accesses |>.getD []) := by
  cases one with
  | «local» running step =>
    rcases local_change (tid := tid) step with f | ⟨e,atE,f⟩
    · exact frame_of_keep ⟨f.raw,f.blocks,f.next⟩
    · refine ⟨f.next,?_⟩
      intro b below avoid live
      have prev : Live b (loadThread w t).state := ⟨live.size,live.bytes⟩
      have result := f.preserves b below (fun a mem q cell => by
        rw [show (loadThread w t).state = _ from rfl,different_stack] at mem
        obtain ⟨ev,he,hm⟩ := reports (ix := ix) running atE mem
        exact avoid _ (by simp [he,hm]) q cell) prev
      exact ⟨result.size,result.bytes⟩
  | _ => exact frame_of_keep ⟨rfl,rfl,Int.le_refl _⟩

theorem host_footprint (h : Host.transition m tid i = some (n,a)) :
    FootprintFrame m.world.state n.world.state ((Host.event m tid ix).map Race.Event.accesses |>.getD []) := by
  have ordinary {out eff} (hh : Host.stepCore m tid = some (out,eff)) :
      FootprintFrame m.world.state out.world.state ((Host.event m tid ix).map Race.Event.accesses |>.getD []) := by
    obtain ⟨w,step,hh⟩ := Option.bind_eq_some_iff.mp hh
    cases hh
    unfold Concurrent.step at step
    split at step
    · cases step
    · obtain ⟨t,ht,ha⟩ := Option.bind_eq_some_iff.mp step
      have one := advance_sound ha
      simpa only [Host.event,ht,Option.bind_some] using frame_event (ix := ix) one
  simp only [Host.transition,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,t,_,h⟩ := h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact frame_of_keep ⟨rfl,rfl,Int.le_refl _⟩
  · split at h
    · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact frame_of_keep ⟨rfl,rfl,Int.le_refl _⟩
    · exact ordinary h
  · exact ordinary h

/-- No client heap-preservation premise is necessary: respecting the private
addresses in actual outgoing footprints suffices, even for allocating callers. -/
theorem frames_of_separation {source : Linked.Source program}
    (separate : ∀ m, Linked.Prefix source m → ∀ ev ∈ m.memory.externalEvents,
      ∀ b ∈ m.memory.issued, Avoids b ev.accesses) : FramesCaptions source := by
  intro m run aligned t i n effect idle step
  have f := host_footprint (ix := m.memory.history.length) step
  refine ⟨f.next,?_⟩
  intro who c ac live
  have inv := Separation.invariant (Linked.memory_reach run)
  have issued := (inv.cursor who c ac).1
  apply f.preserves _ (aligned ▸ inv.below _ issued) _ live
  let fallback := Separation.event m.memory t .memory []
  let ev := (Host.event m.core t m.memory.history.length).getD fallback
  let ns := Separation.clientStep m.memory t ev.action ev.accesses
    ((n.world.state.next-m.core.world.state.next).toNat)
  let next : Linked.Machine := {m with core := n, memory := ns}
  have st : Linked.ordinary m t i = some next := by simp [Linked.ordinary,step,next,ns,ev,fallback]
  have later := Linked.Prefix.step run (Linked.Step.core idle st)
  have out := separate next later (Separation.event m.memory t ev.action ev.accesses) (.head _) c.block issued
  change Avoids c.block ev.accesses at out
  unfold ev fallback at out
  cases h : Host.event m.core t m.memory.history.length <;> simpa [h] using out

/-- A caller that respects private addresses automatically gets the full
readability guarantee for literal captions, with no byte-lifetime premise. -/
theorem text_readable {source : Linked.Source program}
    (caller : ∀ m, Linked.Prefix source m → Separation.CallerContract m.memory)
    (run : Linked.Prefix source m) (ac : m.memory.active tid = some c) :
    ReadableBytes m.core.world.state c.block.base (byteCount c.block.caption) := by
  have frame := frames_of_separation (source := source) (by
    intro s reached e he b hb a ha q eq
    exact (caller _ reached).separates e he a ha b hb q eq)
  exact ((captions_live run frame).2 _ _ ac).readable

end Cjr.Webview

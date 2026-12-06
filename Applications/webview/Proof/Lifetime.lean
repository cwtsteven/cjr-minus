import RaceFreedom

namespace Cjr.Webview
open Concurrent

/-- The projection used to relate a private allocation to the real CJR heap. -/
structure Live (b : Separation.Block) (s : State) : Prop where
  size : s.blocks.lookup ⟨b.base⟩ = some (capacity b.caption)
  bytes : ∀ q, b.contains q → ∃ n : Int, s.raw.lookup ⟨q⟩ = some (.lit (.int n)) ∧ 0 ≤ n ∧ n ≤ 255

/-- Heap obligation at a copy boundary and at each of its reads. Happens-before
for conflicting actions is the independent orders field of CallerContract. -/
def ReadableBytes (s : State) (p : Loc) (n : Nat) : Prop :=
  ∀ i < n, ∃ byte : Int, s.raw.lookup ⟨p+i⟩ = some (.lit (.int byte)) ∧ 0 ≤ byte ∧ byte ≤ 255

theorem Live.readable (live : Live b s) : ReadableBytes s b.base (byteCount b.caption) := by
  intro i hi
  apply live.bytes
  exact ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg _),
    Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hi (Nat.le_max_left ..))) _⟩

theorem borrow_read (live : ReadableBytes s p n) (index : i < n) :
    ∃ byte : Int, 0 ≤ byte ∧ byte ≤ 255 ∧
      baseStep (.load (.val (.lit (.ptr (p+i))))) s = some (.val (.lit (.int byte)),s) := by
  obtain ⟨byte,h,lo,hi⟩ := live i index
  exact ⟨byte,lo,hi,byte_read _ _ _ h⟩

/-- The successful ABI call retains no CJR value in the host session. Its
result expression loads the supplied positions and converts each to a scalar. -/
theorem fromUtf8_borrow (live : ReadableBytes heap p n) (host : Host.Session) (input : Host.Input) :
    Host.dispatch host input .utf8 [.lit (.ptr p),.lit (.int n)] = some (Host.copyExpr p n,host) ∧
    ∀ i < n, ∃ byte : Int, 0 ≤ byte ∧ byte ≤ 255 ∧
      baseStep (.load (.val (.lit (.ptr (p+i))))) heap = some (.val (.lit (.int byte)),heap) ∧
      binOpEval .plus (.lit (.int byte)) (.lit (.int 0)) = some (.lit (.int byte)) := by
  constructor
  · simp [Host.dispatch,guard]
  · intro i hi
    obtain ⟨byte,lo,hi,read⟩ := borrow_read live hi
    exact ⟨byte,lo,hi,read,by simp [binOpEval]⟩

private theorem init_lookup (p q : Loc) (n : Nat) :
    (initCells p n).lookup ⟨q⟩ = if p ≤ q ∧ q < p+n then some (.lit (.int 0)) else none := by
  induction n with
  | zero => simp [initCells,FMap.lookup]
  | succ n ih =>
    by_cases eq : q = p+n
    · subst q
      rw [initCells,FMap.lookup_insert,if_pos]
      exact ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg _),Int.add_lt_add_left (Int.ofNat_lt.mpr (Nat.lt_succ_self _)) _⟩
    · rw [initCells,FMap.lookup_insert_ne _ _ _ _ (by simpa using eq),ih]
      have iff : (p ≤ q ∧ q < p+(n:Int)) ↔ (p ≤ q ∧ q < p+((n+1:Nat):Int)) := by
        simp only [Int.natCast_succ]; simp_all only [Loc]; omega
      simp only [iff]

theorem free_outside (p q : Loc) (n : Nat) (s : FMap RawId Val)
    (out : ¬(p ≤ q ∧ q < p+n)) : (freeCells p n s).lookup ⟨q⟩ = s.lookup ⟨q⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [freeCells,FMap.lookup_erase_ne _ _ _ (by intro eq; have heq := congrArg RawId.loc eq; dsimp at heq; simp only [Int.natCast_succ] at out; simp_all only [Loc]; omega)]
    exact ih (by simp only [Int.natCast_succ] at out; simp_all only [Loc]; omega)

private theorem newly_live (s : State) (tid : ThreadId) (caption : String) :
    Live ⟨s.next,tid,caption⟩
      {s with raw := (initCells s.next (capacity caption)).union s.raw,
              blocks := s.blocks.insert ⟨s.next⟩ (capacity caption), next := s.next + capacity caption} := by
  constructor
  · exact FMap.lookup_insert ..
  · intro q h
    change s.next ≤ q ∧ q < s.next + capacity caption at h
    exact ⟨0,by rw [FMap.lookup_union,init_lookup,if_pos h],by decide,by decide⟩

theorem old_live (live : Live b s) (below : b.base + capacity b.caption ≤ s.next) :
    Live b {s with raw := (initCells s.next n).union s.raw,
                   blocks := s.blocks.insert ⟨s.next⟩ n, next := s.next+n} := by
  have pos : 0 < (capacity b.caption : Int) := by unfold capacity; simp_all only [Loc]; omega
  constructor
  · rw [FMap.lookup_insert_ne _ _ _ _ (by intro eq; have heq := congrArg RawId.loc eq; dsimp at heq; simp_all only [Loc]; omega)]
    exact live.size
  · intro q h
    obtain ⟨v,hv,lo,hi⟩ := live.bytes q h
    have out : ¬(s.next ≤ q ∧ q < s.next+n) := by have hi : q < b.base + capacity b.caption := h.2; simp_all only [Loc]; omega
    exact ⟨v,by rw [FMap.lookup_union,init_lookup,if_neg out]; exact hv,lo,hi⟩

private theorem free_last (s : String) :
    (byteOps s).Pairwise (fun a _ => a ≠ .free) := by
  have yes {A : Type} (xs : List A) : xs.Pairwise (fun _ _ => True) := by
    induction xs <;> simp_all
  simp [byteOps,List.pairwise_append,List.pairwise_map,yes]
  rintro _ _ _ _ rfl _ _; simp

theorem cursor_suffix (r : Separation.Reach s) : ∀ tid c, s.active tid = some c →
    c.pending <:+ (byteOps c.block.caption).tail := by
  induction r with
  | initial => simp
  | step _ one ih =>
    cases one with
    | @beginText _ who caption _ =>
      intro tid c hc; by_cases eq : tid = who
      · subst tid; simp [Separation.startCaption] at hc; subst c; exact List.suffix_refl _
      · exact ih _ _ (by simpa [Separation.startCaption,eq] using hc)
    | @byte cur op rest _ who active pending =>
      intro tid c hc; by_cases eq : tid = who
      · subst tid; cases rest with
        | nil => simp [Separation.advanceCaption] at hc
        | cons a as =>
          simp [Separation.advanceCaption] at hc; subst c
          exact (List.suffix_cons ..).trans (pending ▸ ih _ _ active)
      · exact ih _ _ (by simpa [Separation.advanceCaption,eq] using hc)
    | caller => exact ih

private theorem store_live (live : Live b s) (byte : UInt8) :
    Live b {s with raw := s.raw.insert ⟨p⟩ (.lit (.int byte.toNat))} := by
  constructor
  · exact live.size
  · intro q h; by_cases eq : q = p
    · subst q
      exact ⟨byte.toNat,FMap.lookup_insert ..,Int.natCast_nonneg _,
        by have bound := byte.toNat_lt; omega⟩
    · obtain ⟨n,hn,lo,hi⟩ := live.bytes q h
      exact ⟨n,by rw [FMap.lookup_insert_ne _ _ _ _ (by simpa using eq),hn],lo,hi⟩

private theorem free_live {d : Separation.Block} (live : Live b s) (sep : ∀ q, b.contains q → ¬d.contains q) :
    Live b {s with raw := freeCells d.base (capacity d.caption) s.raw, blocks := s.blocks.erase ⟨d.base⟩} := by
  have self (x : Separation.Block) : x.contains x.base := by
    unfold Separation.Block.contains capacity; simp only [Loc] at *; omega
  have ne : b.base ≠ d.base := by
    intro eq; exact sep _ (self b) (eq ▸ self d)
  constructor
  · rw [FMap.lookup_erase_ne _ _ _ (by simpa using ne)]; exact live.size
  · intro q inside
    obtain ⟨v,h,lo,hi⟩ := live.bytes q inside
    exact ⟨v,by rw [free_outside _ _ _ _ (sep _ inside),h],lo,hi⟩

/-- A caller step may operate on its own heap. It must preserve cells and
allocation metadata owned by an in-flight caption. -/
def FramesCaptions (source : Linked.Source program) : Prop :=
  ∀ m, Linked.Prefix source m → m.memory.next = m.core.world.state.next → ∀ t input n effect,
    m.memory.active t = none →
    Host.transition m.core t input = some (n,effect) →
    m.core.world.state.next ≤ n.world.state.next ∧
    ∀ who c, m.memory.active who = some c → Live c.block m.core.world.state → Live c.block n.world.state

private theorem byte_effect {c : Separation.Cursor} {s z : State}
    (live : Live c.block s)
    (step : baseStep (Linked.instruction c.block.base op) s = some (result,z)) :
    z.next = s.next ∧ ∀ b, Live b s →
      (op = .free → ∀ q, b.contains q → ¬c.block.contains q) → Live b z := by
  cases op with
  | init => cases step
  | read i =>
    change (s.raw.lookup _ >>= fun v => some (Expr.val v,s)) = _ at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    cases step; exact ⟨rfl,fun _ l _ => l⟩
  | write i b =>
    change (s.raw.lookup ⟨c.block.base+i⟩ >>= fun _ => some (unitExpr,{s with raw := s.raw.insert ⟨c.block.base+i⟩ (.lit (.int b.toNat))})) = _ at step
    obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
    cases step; exact ⟨rfl,fun _ l _ => store_live l b⟩
  | free =>
    simp only [Linked.instruction,cleanup _ _ live.size] at step
    cases step; exact ⟨rfl,fun _ l sep => free_live l (sep rfl)⟩

theorem captions_live {source : Linked.Source program} (run : Linked.Prefix source m)
    (client : FramesCaptions source) :
    m.memory.next = m.core.world.state.next ∧
    ∀ tid c, m.memory.active tid = some c → Live c.block m.core.world.state := by
  induction run with
  | init => exact ⟨rfl,by intro t c h; cases h⟩
  | @step m _ prev one ih =>
    obtain ⟨aligned,alive⟩ := ih
    have reach := Linked.memory_reach prev
    have inv := Separation.invariant reach
    cases one with
    | @enter _ _ caption _ who _ _ _ _ _ idle _ run =>
      simp only [Linked.beginLiteral,allocation,Option.pure_def] at run
      cases run
      refine ⟨congrArg (· + (capacity caption : Int)) aligned,?_⟩
      intro tid cur hc
      by_cases eq : tid = who
      · subst tid; simp [Separation.startCaption] at hc; subst cur
        simpa only [aligned] using newly_live m.core.world.state who caption
      · have prior : m.memory.active tid = some cur := by simpa [Separation.startCaption,eq] using hc
        exact old_live (alive _ _ prior) (aligned ▸ inv.below _ (inv.cursor _ _ prior).1)
    | @byte _ c op rest _ who _ _ cursor pending _ run =>
      simp only [Linked.byteStep,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
      obtain ⟨⟨result,z⟩,hs,bytes,_,rfl⟩ := run
      obtain ⟨same,keep⟩ := byte_effect (alive _ _ cursor) hs
      have states (t : Thread) : (if rest.isEmpty then putThread {m.core.world with state := z} who t else {m.core.world with state := z}).state = z := by
        split <;> rfl
      dsimp only
      rw [states]
      refine ⟨aligned.trans same.symm,?_⟩
      intro tid cur hc; by_cases eq : tid = who
      · subst tid; cases rest with
        | nil => simp [Separation.advanceCaption] at hc
        | cons x xs =>
          simp [Separation.advanceCaption] at hc; subst cur
          apply keep _ (alive _ _ cursor)
          intro freed
          have ordered := (free_last _).tail.sublist (cursor_suffix reach _ _ cursor).sublist
          rw [pending] at ordered
          exact False.elim ((List.pairwise_cons.mp ordered).1 x (.head _) freed)
      · have prior : m.memory.active tid = some cur := by simpa [Separation.advanceCaption,eq] using hc
        apply keep _ (alive _ _ prior)
        intro _ q inside
        obtain ⟨a,oa,_⟩ := inv.cursor _ _ prior
        obtain ⟨b,ob,_⟩ := inv.cursor _ _ cursor
        exact inv.disjoint _ a _ b (fun same => eq (oa.symm.trans ((congrArg Separation.Block.owner same).trans ob))) q inside
    | core idle run =>
      simp only [Linked.ordinary,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at run
      obtain ⟨⟨n,_⟩,step,rfl⟩ := run
      obtain ⟨mono,frame⟩ := client _ prev aligned _ _ _ _ idle step
      refine ⟨?_,fun t c hc => frame _ _ hc (alive _ _ hc)⟩
      dsimp only [Separation.clientStep]; rw [aligned]; omega

/-- A scheduled literal cannot block on a missing, retired, or non-byte cell.
The assertion covers every string, including an empty UTF-8 payload. -/
theorem caption_step_enabled {source : Linked.Source program} (run : Linked.Prefix source m)
    (client : FramesCaptions source) (active : m.memory.active tid = some c)
    (work : c.pending = op :: rest) (t : Thread) :
    (Linked.byteStep m tid t c op rest).isSome = true := by
  have reach := Linked.memory_reach run
  have live := (captions_live run client).2 _ _ active
  have suffix := cursor_suffix reach _ _ active
  have mem := (Separation.invariant reach).cursor _ _ active
  have member := mem.2.2 op (work ▸ .head _)
  have inside {q} (a : Race.Access) (ha : a ∈ op.footprint c.block.base (capacity c.block.caption))
      (eq : a.cell = .raw q) : c.block.contains q := by
    obtain ⟨p,h,lo,hi⟩ := byteOp_within member ha
    rw [eq] at h; cases h; exact ⟨lo,hi⟩
  cases op with
  | init =>
    have inTail := suffix.subset (work ▸ List.Mem.head _)
    simp [byteOps,List.mem_map] at inTail
  | write i b =>
    obtain ⟨v,hv,_,_⟩ := live.bytes _ (inside _ (.head _) rfl)
    simp [Linked.byteStep,Linked.instruction,byte_write _ _ _ _ hv,Linked.readBack]
  | read i =>
    obtain ⟨v,hv,lo,hi⟩ := live.bytes _ (inside _ (.head _) rfl)
    simp [Linked.byteStep,Linked.instruction,byte_read _ _ _ hv,Linked.readBack,Linked.byteVal,lo,hi,guard]
  | free =>
    simp [Linked.byteStep,Linked.instruction,cleanup _ _ live.size,Linked.readBack]

theorem controls_frame : FramesCaptions Linked.fixtureSource := by
  intro m run _ tid i n a _ step
  have f := Shell.host_frame step (shell_invariant run (by decide +kernel)).1
  exact ⟨f.next,fun _ _ _ live => ⟨f.blocks ▸ live.size, fun q h => f.raw ▸ live.bytes q h⟩⟩

theorem controls_caption_readable (run : Linked.Prefix Linked.fixtureSource m)
    (active : m.memory.active tid = some c) :
    ReadableBytes m.core.world.state c.block.base (byteCount c.block.caption) :=
  ((captions_live run controls_frame).2 _ _ active).readable

end Cjr.Webview

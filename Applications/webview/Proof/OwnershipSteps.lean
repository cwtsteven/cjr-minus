import Ownership

/-! Preservation on the ordinary concurrent CJR machine. The allocation ledger records every issued block for comparing accesses even after deallocation. -/
namespace Cjr.Webview.Direct
open Concurrent Exceptions

def allocSize : Expr → Option Int
  | .alloc (.val (.lit (.int n))) => some n
  | _ => none

def book (rs : Palette) (t : ThreadId) (s : State) (e : Expr) :=
  match allocSize e with
  | some n => (⟨t,s.next,n.toNat⟩ : Region) :: rs
  | none => rs

theorem book_ext : rs ⊆ book rs t s e := by
  unfold book; split <;> simp

theorem alloc_shape (h : allocSize e = some n) : e = .alloc (.val (.lit (.int n))) := by
  unfold allocSize at h; split at h <;> cases h; rfl

structure Arena (rs : Palette) (s : State) : Prop where
  positive : ∀ r ∈ rs, 0 < r.size
  below : ∀ r ∈ rs, r.base + r.size ≤ s.next
  disjoint : ∀ r ∈ rs, ∀ u ∈ rs, r ≠ u → ∀ p, Covers r p → ¬Covers u p
  blocks : ∀ p n, s.blocks.lookup ⟨p⟩ = some n → ∃ r ∈ rs, r.base = p ∧ r.size = n

theorem Arena.frame (inv : Arena rs s) (same : z.blocks = s.blocks) (next : s.next ≤ z.next) : Arena rs z :=
  ⟨inv.positive,fun r mem => Int.le_trans (inv.below r mem) next,inv.disjoint,same ▸ inv.blocks⟩

theorem Arena.allocate (inv : Arena rs s) (pos : 0 < n) :
    Arena ((⟨t,s.next,n.toNat⟩ : Region) :: rs)
      {s with blocks := s.blocks.insert ⟨s.next⟩ n.toNat, raw := raw, next := s.next+n} := by
  let b : Region := ⟨t,s.next,n.toNat⟩
  have sep : ∀ r ∈ rs, ∀ p, Covers r p → ¬Covers b p := by
    intro r hr p inside overlap
    exact Int.not_lt_of_ge (Int.le_trans (inv.below r hr) overlap.1) inside.2
  constructor
  · intro r hr; rcases List.mem_cons.mp hr with rfl | old
    · dsimp; omega
    · exact inv.positive _ old
  · intro r hr; rcases List.mem_cons.mp hr with rfl | old
    · dsimp; rw [Int.toNat_of_nonneg (Int.le_of_lt pos)]; exact Int.le_refl _
    · exact Int.le_trans (inv.below _ old) (Int.le_add_of_nonneg_right (Int.le_of_lt pos))
  · intro r hr u hu ne p h
    rcases List.mem_cons.mp hr with rfl | hr <;> rcases List.mem_cons.mp hu with rfl | hu
    · exact False.elim (ne rfl)
    · exact fun inU => sep _ hu _ inU h
    · exact sep _ hr _ h
    · exact inv.disjoint _ hr _ hu ne _ h
  · intro p m h; by_cases eq : p = s.next
    · subst p; simp at h; exact ⟨_,.head _,rfl,h⟩
    · obtain ⟨r,mem,addr,size⟩ := inv.blocks p m (by
        simpa [FMap.lookup_insert_ne _ _ _ _ (show (⟨p⟩ : RawId) ≠ ⟨s.next⟩ by simpa using eq)] using h)
      exact ⟨r,.tail _ mem,addr,size⟩

theorem head_arena (h : baseStep e s = some (r,z)) (inv : Arena rs s) : Arena (book rs t s e) z := by
  cases sz : allocSize e with
  | some n =>
    obtain rfl := alloc_shape sz
    change (if n > 0 then some (_,_) else none) = _ at h
    split at h <;> cases h
    exact inv.allocate (by assumption)
  | none =>
    simp only [book,sz]
    cases head_change h with
    | keep f => exact inv.frame f.blocks f.next
    | store _ => exact inv.frame rfl (Int.le_refl _)
    | alloc => cases sz
    | @free n p _ hv =>
      refine ⟨inv.positive,inv.below,inv.disjoint,?_⟩
      intro q m mem; by_cases eq : q = p
      · subst q; simp [Exceptions.lookup_erased_self] at mem
      · exact inv.blocks _ _ (by simpa [FMap.lookup_erase_ne _ _ _ (show (⟨q⟩ : RawId) ≠ ⟨p⟩ by simpa using eq)] using mem)

def Allowed (rs : Palette) (t : ThreadId) (a : Race.Access) := match a.cell with
  | .stack who _ _ => who = t
  | .raw q => Cell rs t q
  | .object _ _ => False

theorem Allowed.weaken (sub : rs ⊆ ss) (h : Allowed rs t a) : Allowed ss t a := by
  unfold Allowed at *; cases eq : a.cell <;> rw [eq] at h <;> first | exact h | (obtain ⟨r,mem,rest⟩ := h; exact ⟨r,sub mem,rest⟩)

theorem typed_accesses (ty : Typed rs t e k) (inv : Arena rs s) :
    ∀ a ∈ Race.accesses t s e, Allowed (book rs t s e) t a := by
  unfold Race.accesses; split
  case h_1 n =>
    cases ty
    intro a h; obtain ⟨i,hi,rfl⟩ := rawCells_within h
    exact ⟨_,.head _,rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _),Int.add_lt_add_left (Int.ofNat_lt.mpr hi) _⟩
  case h_2 p =>
    cases ty with
    | free ptr =>
      rename_i cap
      obtain ⟨base,eq,mem⟩ := typedVal ptr
      cases eq
      cases h : s.blocks.lookup ⟨p⟩ with
      | none => simp [Race.rawCells]
      | some n =>
        obtain ⟨reg,hr,addr,sz⟩ := inv.blocks _ _ h
        have same : reg = ⟨t,p,cap⟩ := by
          apply Classical.byContradiction
          intro ne
          apply inv.disjoint reg hr _ mem ne p
          · rw [← addr]; exact ⟨Int.le_refl _,Int.lt_add_of_pos_right _ (Int.ofNat_lt.mpr (inv.positive _ hr))⟩
          · exact ⟨Int.le_refl _,Int.lt_add_of_pos_right _ (Int.ofNat_lt.mpr (inv.positive _ mem))⟩
        cases same
        intro a ha; obtain ⟨i,hi,rfl⟩ := rawCells_within ha
        exact ⟨_,mem,rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _),Int.add_lt_add_left (Int.ofNat_lt.mpr (sz ▸ hi)) _⟩
  case h_3 p | h_4 p _ =>
    cases ty
    have hp := typedVal (rs := rs) (t := t) (k := .address) (v := .lit (.ptr p)) (by assumption)
    obtain ⟨q,eq,own⟩ := hp; cases eq
    intro a ha; simp at ha; subst a; exact own
  all_goals first | cases ty | skip
  all_goals simp [Allowed]

local macro "operand " arg:term " at " step:ident : tactic =>
  `(tactic| cases ($arg) <;> try (change none = some _ at $(⟨step.raw⟩); contradiction))

local macro "result_of " step:ident : tactic =>
  `(tactic| (change some (_,_) = some (_,_) at $(⟨step.raw⟩); injection $step with pair; cases pair))

local macro "scalar_result " step:ident : tactic =>
  `(tactic| (obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp $step; cases eq; exact .val trivial))

set_option maxHeartbeats 2000000 in
theorem head_typed (ty : Typed rs t e k) (h : baseStep e s = some (r,z)) :
    Typed (book rs t s e) t r k := by
  cases ty
  all_goals try (change none = some _ at h; contradiction)
  case call fn copy arg f a =>
    operand fn at h; rename_i v
    obtain ⟨name,eq,_⟩ := typedVal f
    subst v; operand arg at h
    result_of h; exact .marker _
  case letE init _ _ body a b =>
    operand init at h; result_of h; exact b _ (List.Subset.refl _) _ (typedVal a)
  case varBind init _ body a b =>
    operand init at h; result_of h; exact .pop (b _ (List.Subset.refl _) _)
  case pop e _ a => operand e at h; result_of h; exact .val trivial
  case stackLoad e a =>
    operand e at h; rename_i v; operand v at h; rename_i l; operand l at h
    scalar_result h
  case stackAssign e rhs a b =>
    operand e at h; rename_i v; operand v at h; rename_i l; operand l at h; operand rhs at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq; exact .val trivial
  case bin e f _ a b =>
    operand e at h; operand f at h; scalar_result h
  case proj e _ a =>
    operand e at h; rename_i v; operand v at h; scalar_result h
  case branch e f g a b c =>
    operand e at h; rename_i v; operand v at h; rename_i l; operand l at h; rename_i flag
    cases flag <;> result_of h <;> first | exact b | exact c
  case loop e f a b =>
    result_of h; exact .branch a (.seq b (.loop a b)) (.val trivial)
  case seq e f a b =>
    operand e at h; result_of h; exact b
  case tuple es vs elts =>
    cases es with
    | nil => result_of h; exact .val trivial
    | cons a as => operand a at h; result_of h; exact .tuple (fun e he => elts _ (.tail _ he))
  case copyTuple es vs vs' eq ready =>
    subst es; cases vs' with
    | nil => result_of h; exact .val (by simpa using ready)
    | cons v vals =>
      result_of h
      exact .copyTuple rfl (by simpa [List.append_assoc] using ready)
  case alloc n pos =>
    have gt : (n : Int) > 0 := Int.ofNat_lt.mpr pos
    change (if (n : Int) > 0 then some (_,_) else none) = _ at h
    rw [if_pos gt] at h; cases h
    exact .val ⟨_,rfl,by simp [book,allocSize]⟩
  case offset p n i bound a =>
    operand p at h; rename_i v; obtain ⟨base,rfl,mem⟩ := typedVal a
    result_of h
    exact .val ⟨_,rfl,_,mem,rfl,Int.le_add_of_nonneg_right (Int.natCast_nonneg _),
      Int.add_lt_add_left (Int.ofNat_lt.mpr bound) _⟩
  case store p e a b =>
    operand p at h; rename_i v; obtain ⟨q,rfl,_⟩ := typedVal a; operand e at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq; exact .val trivial
  case load p a =>
    operand p at h; rename_i v; obtain ⟨q,rfl,_⟩ := typedVal a; scalar_result h
  case free p _ a =>
    operand p at h; rename_i v; obtain ⟨q,rfl,_⟩ := typedVal a
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq; exact .val trivial

def decideBook (rs : Palette) (t : ThreadId) (s : State) : Control → Palette
  | .eval e => book rs t s e
  | .complete _ => rs

def ResultOK (rs : Palette) (t : ThreadId) (k : Kind) : Completion → Prop
  | .returned v => V rs t k v
  | .raised _ => True

def CtrlOK (rs : Palette) (t : ThreadId) (k : Kind) : Control → Prop
  | .eval e => Typed rs t e k
  | .complete c => ResultOK rs t k c

def Good (rs : Palette) (t : ThreadId) (ctrl : Control) (fs : List Frame) :=
  ∃ k, CtrlOK rs t k ctrl ∧ Frames rs t fs k

theorem Good.weaken (sub : rs ⊆ ss) (g : Good rs t c fs) : Good ss t c fs := by
  obtain ⟨k,h,f⟩ := g; refine ⟨k,?_,f.weaken sub⟩
  cases c with
  | eval => exact Typed.weaken sub h
  | complete v => cases v <;> first | exact V.weaken sub h | trivial

theorem decomp_no_alloc (parts : decompose e = (k::ks,r)) : allocSize e = none := by
  cases sz : allocSize e with
  | none => rfl
  | some n => cases alloc_shape sz; cases parts

theorem local_safe (step : Exceptions.Step a b) (good : Good rs t a.control a.frames) (inv : Arena rs a.state) :
    let after := decideBook rs t a.state a.control
    Good after t b.control b.frames ∧ Arena after b.state := by
  obtain ⟨k,h,f⟩ := good
  cases step
  case core red =>
    exact ⟨⟨_,head_typed h red,f.weaken book_ext⟩,head_arena red inv⟩
  case value =>
    exact ⟨⟨_,typedVal h,f⟩,inv⟩
  case newException | throwOperand => cases h
  case enterTry =>
    cases h with
    | protect body cl => exact ⟨⟨_,body,.handler cl f⟩,inv⟩
  case decompose parts =>
    simp only [decideBook,book,decomp_no_alloc parts]
    rename_i e ctx ks r fs heap
    have eq := decompose_fill e
    rw [parts] at eq
    change fill (ctx::ks) r = e at eq
    have body : Typed rs t (fill (ctx::ks) r) k := eq.symm ▸ h
    obtain ⟨j,typed,fs⟩ := decompose_typed body f
    exact ⟨⟨_,typed,by simpa [List.append_assoc] using fs⟩,inv⟩
  case resume =>
    cases f with
    | ctx post rest => exact ⟨⟨_,post _ (List.Subset.refl _) _ h,rest⟩,inv⟩
  case unwind =>
    cases f with
    | ctx _ rest =>
      refine ⟨⟨_,trivial,rest⟩,?_⟩
      cases ‹CtxItem› <;> exact inv.frame rfl (Int.le_refl _)
  case raise | throwRaised | ensure => cases f
  case tryReturn | uncaught =>
    cases f with
    | handler cl rest => exact ⟨⟨_,cl,.finallyF rest⟩,inv⟩
  case caught _ hit => cases f; cases hit
  case finallyReturn =>
    cases f with
    | finallyF tail =>
      refine ⟨⟨_,?_,tail⟩,inv⟩
      cases ‹Completion› <;> trivial
  case finallyRaise => cases f with | finallyF tail => exact ⟨⟨_,trivial,tail⟩,inv⟩

def ledger (rs : Palette) (tid : ThreadId) (w : World) (t : Thread) :=
  if t.status = .running then decideBook rs tid w.state t.control else rs

theorem ledger_ext : rs ⊆ ledger rs tid w t := by
  unfold ledger; split
  · cases t.control <;> first | exact book_ext | exact List.Subset.refl _
  · exact List.Subset.refl _

def WaitOK (t : Thread) := ∀ f, t.status = .waiting f → t.control = .eval (.get (.val (.lit (.future f))))
def Task (rs : Palette) (tid : ThreadId) (t : Thread) :=
  Good rs tid t.control t.frames ∧ WaitOK t

structure WorldSafe (rs : Palette) (w : World) : Prop where
  arena : Arena rs w.state
  tasks : ∀ tid t, w.threads.lookup tid = some t → Task rs tid t

private theorem updated {K S : Type} [DecidableEq K] {m : FMap K S} {P : K → S → Prop} {k : K} {v : S}
    (old : ∀ l v, m.lookup l = some v → P l v) (new : P k v) :
    ∀ l u, (m.insert k v).lookup l = some u → P l u := by
  intro l u h; by_cases eq : l = k
  · subst l; simp at h; exact h ▸ new
  · exact old _ _ (by simpa [FMap.lookup_insert_ne _ _ _ _ eq] using h)

private theorem installed (safe : WorldSafe rs w) (tk : Task rs tid t) : WorldSafe rs (putThread w tid t) :=
  ⟨safe.arena,updated safe.tasks tk⟩

theorem world_safe (one : ThreadStep w tid t z) (safe : WorldSafe rs w) (found : w.threads.lookup tid = some t) :
    WorldSafe (ledger rs tid w t) z := by
  obtain ⟨good,wait⟩ := safe.tasks _ _ found
  obtain ⟨k,h,f⟩ := good
  cases one with
  | «local» run step =>
    have base := safe.arena.frame (z := (loadThread w t).state) rfl (Int.le_refl _)
    obtain ⟨g,keep⟩ := local_safe step ⟨k,h,f⟩ base
    have equal : decideBook rs tid (loadThread w t).state t.control = ledger rs tid w t := by
      simp only [ledger,run]
      cases t.control with
      | complete => rfl
      | eval e => unfold decideBook book; split <;> rfl
    change Good (decideBook rs tid (loadThread w t).state t.control) _ _ _ at g
    rw [equal] at g
    rw [show decideBook rs tid (loadThread w t).state (loadThread w t).control = _ from equal] at keep
    refine ⟨keep.frame rfl (Int.le_refl _),updated (fun who th mem =>
      ⟨(safe.tasks _ _ mem).1.weaken ledger_ext,(safe.tasks _ _ mem).2⟩) ⟨g,?_⟩⟩
    intro _ waiting; simp_all
  | spawn run eq _ _ =>
    simp [ledger,run,eq,decideBook,book,allocSize]
    rw [eq] at h; cases h with
    | spawn child =>
      refine ⟨safe.arena,updated (updated safe.tasks ⟨⟨.data,trivial,f⟩,?_⟩) ⟨⟨_,child _ (List.Subset.refl _) _,.done⟩,?_⟩⟩
      · intro _ waiting; simp_all
      · intro _ waiting; cases waiting
  | block run eq _ =>
    simp [ledger,run,eq,decideBook,book,allocSize]
    apply installed safe
    exact ⟨⟨_,h,f⟩,fun _ waiting => by cases waiting; exact eq⟩
  | get run eq _ =>
    simp [ledger,run,eq,decideBook,book,allocSize]
    rw [eq] at h; cases h
    apply installed safe
    exact ⟨⟨_,by cases ‹Completion› <;> trivial,f⟩,fun _ w => nomatch w⟩
  | wake waiting _ =>
    simp [ledger,waiting]
    rw [wait _ waiting] at h; cases h
    apply installed safe
    exact ⟨⟨_,by cases ‹Completion› <;> trivial,f⟩,fun _ w => nomatch w⟩
  | publish run eq _ _ _ =>
    simp [ledger,run,eq,decideBook]
    exact ⟨safe.arena,updated safe.tasks ⟨⟨_,h,f⟩,fun _ w => nomatch w⟩⟩
  | retryLock waiting _ =>
    simp [ledger,waiting]
    exact installed safe ⟨⟨_,h,f⟩,fun _ w => nomatch w⟩
  | newMutex _ eq _ | lock _ eq _ _ | waitLock _ eq _ _ | unlock _ eq _ _ | illegalUnlock _ eq _ _ =>
    rw [eq] at h; cases h

theorem all_events (safe : WorldSafe rs w) (lookup : w.threads.lookup tid = some t)
    (ev : eventFor w tid t ix = some e) :
    e.thread = tid ∧ ∀ a ∈ e.accesses, Allowed (ledger rs tid w t) tid a := by
  obtain ⟨⟨k,ty,_⟩,_⟩ := safe.tasks _ _ lookup
  unfold eventFor at ev
  split at ev
  case h_1 | h_2 =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; simp
  case h_3 | h_4 => cases ev; simp
  case h_5 | h_6 => split at ev <;> cases ev <;> simp
  case h_7 => cases ev; simp [Allowed]
  case h_8 =>
    cases ev; refine ⟨rfl,?_⟩
    simp_all only [ledger,if_pos,decideBook,CtrlOK]
    exact typed_accesses ty safe.arena
  case h_9 =>
    dsimp only at ev; split at ev <;> cases ev
    refine ⟨rfl,?_⟩
    simp_all only [ledger,if_pos,decideBook,CtrlOK]
    exact typed_accesses ty safe.arena
  case h_10 => cases ev

end Cjr.Webview.Direct

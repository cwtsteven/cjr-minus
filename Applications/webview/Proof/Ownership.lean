import Framing

/-! Ownership certificates for CJR expressions and their evaluation contexts. Data may travel through a slot or a future. Using a value as a memory address requires a separate ownership proof. -/
namespace Cjr.Webview.Direct
open Concurrent Exceptions

structure Region where
  who : ThreadId
  base : Loc
  size : Nat
  deriving DecidableEq

abbrev Palette := List Region
def Covers (reg : Region) (q : Loc) := reg.base ≤ q ∧ q < reg.base+reg.size

inductive Kind where
  | exact (value : Val) | data | fn (copy : Bool) | buffer (n : Nat) | address | copyArgs

def Cell (rs : Palette) (t : ThreadId) (q : Loc) := ∃ reg ∈ rs, reg.who = t ∧ Covers reg q

def V (rs : Palette) (t : ThreadId) : Kind → Val → Prop
  | .exact w,v => v = w
  | .data, _ => True
  | .fn copy, v => ∃ name, v = Host.token name ∧ (name == "uiUtf8") = copy
  | .buffer n,v => ∃ p, v = .lit (.ptr p) ∧ ⟨t,p,n⟩ ∈ rs
  | .address,v => ∃ p, v = .lit (.ptr p) ∧ Cell rs t p
  | .copyArgs,v => ∃ p n, v = .struct [.lit (.ptr p),.lit (.int n)] ∧
       ∀ i, i < n.toNat → Cell rs t (p+i)

theorem V.weaken (sub : rs ⊆ ss) {k} (h : V rs t k v) : V ss t k v := by
  have extend {q} (cell : Cell rs t q) : Cell ss t q := by
    obtain ⟨reg,mem,rest⟩ := cell; exact ⟨reg,sub mem,rest⟩
  cases k with
  | exact | data | fn => exact h
  | buffer => obtain ⟨p,h,hp⟩ := h; exact ⟨p,h,sub hp⟩
  | address => obtain ⟨p,h,cell⟩ := h; exact ⟨p,h,extend cell⟩
  | copyArgs => obtain ⟨p,n,h,cells⟩ := h; exact ⟨p,n,h,fun i hi => extend (cells i hi)⟩

def argKind (copy : Bool) := if copy then Kind.copyArgs else .data

inductive Typed : Palette → ThreadId → Expr → Kind → Prop where
  | val : V rs t k v → Typed rs t (.val v) k
  | name : Typed rs t (.var name) (.fn (name == "uiUtf8"))
  | marker (name : String) : Typed rs t (.var ("$webview:" ++ name)) .data
  | call (f : Typed rs t fn (.fn copy)) (a : Typed rs t arg (argKind copy)) : Typed rs t (.app fn arg) .data
  | letE (a : Typed rs t init k) (b : ∀ ss, rs ⊆ ss → ∀ v, V ss t k v → Typed ss t (substBinder x v body) result) :
      Typed rs t (.letE x init body) result
  | varBind (a : Typed rs t init .data) (b : ∀ ss, rs ⊆ ss → ∀ l, Typed ss t (substVar x l body) .data) :
      Typed rs t (.varBind x init body) .data
  | pop (a : Typed rs t e .data) : Typed rs t (.pop l e) .data
  | stackLoad (a : Typed rs t e .data) : Typed rs t (.stackLoad e) .data
  | stackAssign (a : Typed rs t e .data) (b : Typed rs t rhs .data) : Typed rs t (.stackAssign e rhs) .data
  | bin (a : Typed rs t e .data) (b : Typed rs t f .data) : Typed rs t (.binOp op e f) .data
  | proj (a : Typed rs t e .data) : Typed rs t (.structLoad e i) .data
  | branch (a : Typed rs t e .data) (b : Typed rs t f .data) (c : Typed rs t g .data) :
      Typed rs t (.ifE e f g) .data
  | loop (a : Typed rs t e .data) (b : Typed rs t f .data) : Typed rs t (.whileE e f) .data
  | seq (a : Typed rs t e .data) (b : Typed rs t f .data) : Typed rs t (.seq e f) .data
  | tuple (typed : ∀ e ∈ es, Typed rs t e .data) : Typed rs t (.struct vs es) .data
  | copyTuple (values : es = vs'.map Expr.val) (ready : V rs t .copyArgs (.struct (vs ++ vs'))) :
      Typed rs t (.struct vs es) .copyArgs
  | protect (a : Typed rs t e .data) (b : Typed rs t f .data) : Typed rs t (.tryE e [] (some f)) .data
  | spawn (body : ∀ ss, rs ⊆ ss → ∀ child, Typed ss child e .data) : Typed rs t (.spawn e) .data
  | get (a : Typed rs t e .data) : Typed rs t (.get e) .data
  | alloc (n : Nat) (pos : 0 < n) : Typed rs t (.alloc (.val (.lit (.int n)))) (.buffer n)
  | offset (v : Typed rs t p (.buffer n)) (i : Nat) (bound : i < n) :
      Typed rs t (.offset p (.val (.lit (.int i)))) .address
  | store (a : Typed rs t p .address) (b : Typed rs t e .data) : Typed rs t (.store p e) .data
  | load (a : Typed rs t p .address) : Typed rs t (.load p) .data
  | free (a : Typed rs t p (.buffer n)) : Typed rs t (.free p) .data

theorem Typed.weaken {rs ss : Palette} (sub : rs ⊆ ss) (h : Typed rs t e k) : Typed ss t e k := by
  induction h with
  | val v => exact .val (v.weaken sub)
  | name => exact .name
  | marker => exact .marker _
  | letE _ b ia _ => exact .letE (ia sub) (fun us ext => b us (List.Subset.trans sub ext))
  | varBind _ b ia _ => exact .varBind (ia sub) (fun us ext => b us (List.Subset.trans sub ext))
  | spawn h _ => exact .spawn (fun us ext => h us (List.Subset.trans sub ext))
  | alloc n pos => exact .alloc n pos
  | copyTuple eq v => exact .copyTuple eq (v.weaken sub)
  | offset _ i bound ih => exact .offset (ih sub) i bound
  | call _ _ f a => exact .call (f sub) (a sub)
  | pop _ a => exact .pop (a sub)
  | stackLoad _ a => exact .stackLoad (a sub)
  | stackAssign _ _ a b => exact .stackAssign (a sub) (b sub)
  | bin _ _ a b => exact .bin (a sub) (b sub)
  | proj _ a => exact .proj (a sub)
  | branch _ _ _ a b c => exact .branch (a sub) (b sub) (c sub)
  | loop _ _ a b => exact .loop (a sub) (b sub)
  | seq _ _ a b => exact .seq (a sub) (b sub)
  | tuple _ f => exact .tuple (fun e mem => f e mem sub)
  | protect _ _ a b => exact .protect (a sub) (b sub)
  | get _ a => exact .get (a sub)
  | store _ _ a b => exact .store (a sub) (b sub)
  | load _ a => exact .load (a sub)
  | free _ a => exact .free (a sub)

theorem typedVal (h : Typed rs t (.val v) k) : V rs t k v := by cases h; assumption

def Post (rs : Palette) (t : ThreadId) (ctx : CtxItem) (input output : Kind) :=
  ∀ ss, rs ⊆ ss → ∀ v, V ss t input v → Typed ss t (fillItem ctx (.val v)) output

private theorem exactHole (good : Typed rs t (fillItem ctx (.val v)) k) :
    ∃ j, Typed rs t (.val v) j ∧ Post rs t ctx j k :=
  ⟨.exact v,.val rfl,fun _ sub _ eq => eq ▸ good.weaken sub⟩

theorem invert (h : Typed rs t (fillItem ctx e) k) :
    ∃ j, Typed rs t e j ∧ Post rs t ctx j k := by
  cases ctx <;> simp only [fillItem] at h <;> cases h
  case letCtx.letE a b =>
    exact ⟨_,a,fun _ sub _ hv => .letE (.val hv) (fun _ ext => b _ (sub.trans ext))⟩
  case varBindCtx.varBind a b =>
    exact ⟨_,a,fun _ sub _ hv => .varBind (.val hv) (fun _ ext => b _ (sub.trans ext))⟩
  case popCtx.pop a => exact ⟨_,a,fun _ _ _ hv => .pop (.val hv)⟩
  case stackLoadCtx.stackLoad a => exact ⟨_,a,fun _ _ _ hv => .stackLoad (.val hv)⟩
  case stackAssignL.stackAssign a b => exact ⟨_,a,fun _ sub _ hv => .stackAssign (.val hv) (b.weaken sub)⟩
  case stackAssignR.stackAssign a b => exact ⟨_,b,fun _ sub _ hv => .stackAssign (a.weaken sub) (.val hv)⟩
  case appL.call f a => exact ⟨_,f,fun _ sub _ hv => .call (.val hv) (a.weaken sub)⟩
  case appR.call f a => exact ⟨_,a,fun _ sub _ hv => .call (f.weaken sub) (.val hv)⟩
  case ifCtx.branch a b c => exact ⟨_,a,fun _ sub _ hv => .branch (.val hv) (b.weaken sub) (c.weaken sub)⟩
  case seqCtx.seq a b => exact ⟨_,a,fun _ sub _ hv => .seq (.val hv) (b.weaken sub)⟩
  case binOpL.bin a b => exact ⟨_,a,fun _ sub _ hv => .bin (.val hv) (b.weaken sub)⟩
  case binOpR.bin a b => exact ⟨_,b,fun _ sub _ hv => .bin (a.weaken sub) (.val hv)⟩
  case allocCtx.alloc => apply exactHole; exact .alloc _ (by assumption)
  case offsetR.offset => apply exactHole; exact .offset (by assumption) _ (by assumption)
  case offsetL.offset => exact ⟨_,by assumption,fun _ _ _ hv => .offset (.val hv) _ (by assumption)⟩
  case storeL.store a b => exact ⟨_,a,fun _ sub _ hv => .store (.val hv) (b.weaken sub)⟩
  case storeR.store a b => exact ⟨_,b,fun _ sub _ hv => .store (a.weaken sub) (.val hv)⟩
  case freeCtx.free a => exact ⟨_,a,fun _ _ _ hv => .free (.val hv)⟩
  case loadCtx.load a => exact ⟨_,a,fun _ _ _ hv => .load (.val hv)⟩
  case structLoadCtx.proj a => exact ⟨_,a,fun _ _ _ hv => .proj (.val hv)⟩
  case getCtx.get a => exact ⟨_,a,fun _ _ _ hv => .get (.val hv)⟩
  case structCtx.tuple h =>
    refine ⟨.data,h _ (.head _),fun _ sub v _ => .tuple ?_⟩
    intro x mem; rcases List.mem_cons.mp mem with rfl | old
    · exact .val trivial
    · exact (h _ (.tail _ old)).weaken sub
  case structCtx.copyTuple vs' eq ok =>
    cases vs' with
    | nil => cases ok
    | cons first rest => cases ok; apply exactHole; exact .copyTuple rfl (by assumption)

inductive Frames (rs : Palette) (t : ThreadId) : List Frame → Kind → Prop where
  | done : Frames rs t [] .data
  | ctx : Post rs t k i o → Frames rs t fs o → Frames rs t (.ordinary k :: fs) i
  | handler : Typed rs t cl .data → Frames rs t fs .data → Frames rs t (.handler [] (some cl) :: fs) .data
  | finallyF : Frames rs t fs .data → Frames rs t (.finally c :: fs) .data

theorem Frames.weaken (sub : rs ⊆ ss) (f : Frames rs t fs k) : Frames ss t fs k := by
  induction f with
  | done => exact .done
  | ctx p _ ih => exact .ctx (fun _ ext => p _ (sub.trans ext)) ih
  | handler h _ ih => exact .handler (h.weaken sub) ih
  | finallyF _ ih => exact .finallyF ih

theorem decompose_typed (h : Typed rs t (fill ks e) k) (frames : Frames rs t fs k) :
    ∃ i, Typed rs t e i ∧ Frames rs t ((ks.map Frame.ordinary).reverse ++ fs) i := by
  induction ks generalizing fs k with
  | nil => exact ⟨_,h,frames⟩
  | cons k ks ih =>
    obtain ⟨i,hi,post⟩ := invert h
    simpa [List.append_assoc] using ih hi (Frames.ctx post frames)

end Cjr.Webview.Direct

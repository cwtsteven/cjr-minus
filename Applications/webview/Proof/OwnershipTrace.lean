import OwnershipSteps

/-! Preservation across the webview ABI and race freedom of unmonitored, fully expanded machine traces. -/
namespace Cjr.Webview.Direct
open Concurrent Exceptions

theorem copy_typed {n : Nat} (cells : ∀ (i : Nat), i < n → Cell rs tid (p+i)) : Typed rs tid (Host.copyExpr p n) .data := by
  apply Typed.tuple
  intro e mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact .bin (.load (.val ⟨_,rfl,cells i (List.mem_range.mp hi)⟩)) (.val trivial)

private theorem token_name {n name : String} (eq : "$webview:" ++ n = "$webview:" ++ name) : n = name := by
  cases n; cases name
  exact congrArg String.mk (congrArg (fun (s : String) => s.toList.drop 9) eq)

private theorem copy_name (found : Host.Op.names.find? (fun (n,_) => tag == "$webview:" ++ n) = some (name,.utf8)) :
    tag = "$webview:" ++ "uiUtf8" := by
  have mem := List.mem_of_find?_eq_some found
  have eq := List.find?_some found
  simp [Host.Op.names] at mem; simpa [mem] using eq

private theorem called (good : Typed rs tid (.app (.val (.recE none none (.var tag))) (.val (.struct args))) k)
    (found : Host.Op.names.find? (fun (n,_) => tag == "$webview:" ++ n) = some (name,op))
    (call : Host.dispatch host i op args = some (result,next)) : Typed rs tid result k := by
  cases good with
  | call fn arg =>
    by_cases copy : op = .utf8
    · subst op
      have key := copy_name found
      obtain ⟨n,eq,flag⟩ := typedVal fn
      change Val.recE none none (.var tag) = .recE none none (.var ("$webview:" ++ n)) at eq
      injection eq with _ _ eq
      injection eq with tagEq
      have nEq := token_name (tagEq.symm.trans key)
      subst n
      simp at flag
      have argsOK := typedVal arg
      rw [flag] at argsOK
      obtain ⟨p,n,shape,own⟩ := argsOK
      cases shape
      change ((guard (0 ≤ n) : Option Unit) >>= fun _ => some (Host.copyExpr p n.toNat,host)) = _ at call
      obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
      cases call
      exact copy_typed own
    · simp only [Host.dispatch,if_neg copy,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at call
      obtain ⟨⟨reply,_⟩,_,rfl,rfl⟩ := call
      cases reply <;> exact .val trivial

private theorem externalStep {t : Thread} (good : WorldSafe rs w) (g : Good rs tid (.eval e) t.frames)
    (running : t.status = .running) : WorldSafe rs (putThread w tid {t with control := .eval e}) := by
  refine ⟨good.arena,?_⟩
  intro who u lookup
  by_cases eq : who = tid
  · subst who
    simp [putThread] at lookup; subst u
    exact ⟨g,fun _ hw => by simp_all⟩
  · exact good.tasks _ _ (by simpa [putThread,FMap.lookup_insert_ne _ _ _ _ eq] using lookup)

theorem host_safe (h : Host.transition m tid i = some (n,a)) (safe : WorldSafe rs m.world) :
    ∃ t, m.world.threads.lookup tid = some t ∧ WorldSafe (ledger rs tid m.world t) n.world := by
  simp only [Host.transition,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,t,ht,h⟩ := h
  refine ⟨t,ht,?_⟩
  obtain ⟨⟨k,hc,frames⟩,_⟩ := safe.tasks _ _ ht
  have core (hh : Host.stepCore m tid = some (n,a)) : WorldSafe (ledger rs tid m.world t) n.world := by
    obtain ⟨w,step,hh⟩ := Option.bind_eq_some_iff.mp hh
    cases hh; unfold Concurrent.step at step
    split at step
    · cases step
    · simp only [ht] at step
      exact world_safe (advance_sound step) safe ht
  split at h
  · rename_i name req
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h; cases h
    unfold Host.request at req; split at req <;> cases req
    rename_i _ run control
    rw [control] at hc
    rw [show ledger rs tid m.world t = rs by simp [ledger,run,control,decideBook,book,allocSize]]
    apply externalStep safe _ run
    refine ⟨_,?_,frames⟩
    cases hc with
    | name => exact .val ⟨_,rfl,rfl⟩
    | marker => exact .val trivial
  · rename_i tag args req
    split at h
    · rename_i name op found
      obtain ⟨⟨result,host⟩,call,h⟩ := Option.bind_eq_some_iff.mp h; cases h
      unfold Host.request at req; split at req <;> cases req
      rename_i _ _ run control
      rw [control] at hc
      rw [show ledger rs tid m.world t = rs by simp [ledger,run,control,decideBook,book,allocSize]]
      exact externalStep safe ⟨_,called hc found call,frames⟩ run
    · exact core h
  · exact core h

def OwnedHistory (rs : Palette) (past : List Race.Event) :=
  ∀ e ∈ past, ∀ a ∈ e.accesses, Allowed rs e.thread a

theorem direct_invariant (initial : Typed [] ⟨0⟩ program .data)
    (run : Host.Prefix ⟨Host.initial program,[],[]⟩ m) :
    ∃ rs, WorldSafe rs m.machine.world ∧ OwnedHistory rs m.history := by
  induction run with
  | refl =>
    refine ⟨[],⟨⟨by simp,by simp,by simp,by intro p n h; cases h⟩,?_⟩,by intro e h; cases h⟩
    intro t u h
    change (if t = ⟨0⟩ then some _ else none) = some u at h
    split at h <;> cases h; rename_i eq; cases eq
    exact ⟨⟨_,initial,.done⟩,fun _ w => nomatch w⟩
  | @snoc old tid i _ _ step ih =>
    obtain ⟨rs,safe,past⟩ := ih
    simp only [Host.advanceWith,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨⟨n,a⟩,transition,h⟩ := step
    cases h
    obtain ⟨t,found,next⟩ := host_safe transition safe
    refine ⟨_,next,?_⟩
    have lift : OwnedHistory (ledger rs tid old.machine.world t) old.history :=
      fun e he a ha => (past e he a ha).weaken ledger_ext
    simp only [Host.event,found,bind,Option.bind_some]
    cases ev : eventFor old.machine.world tid t old.history.length with
    | none => exact lift
    | some e =>
      obtain ⟨who,access⟩ := all_events safe found ev
      intro p hp; rcases List.mem_cons.mp hp with rfl | prior
      · exact who ▸ access
      · exact lift p prior

private theorem exclusive (inv : Arena rs s) (left : Allowed rs t a) (right : Allowed rs u b)
    (other : t ≠ u) : Race.conflicts a b = false := by
  cases ac : a.cell <;> cases bc : b.cell <;>
    simp [Allowed,ac,bc] at left right <;> simp [Race.conflicts,Race.overlaps,ac,bc]
  case raw.raw q q' =>
    obtain ⟨r,hr,rt,ri⟩ := left
    obtain ⟨d,hd,du,di⟩ := right
    have ne : q ≠ q' := by
      intro eq; subst q'
      exact inv.disjoint _ hr _ hd (fun eq => other (rt.symm.trans ((congrArg Region.who eq).trans du))) q ri di
    simp [ne]
  case stack.stack =>
    obtain rfl := left; obtain rfl := right
    have diff {x y : ThreadId} (h : x ≠ y) : (x == y) = false := by
      cases x; cases y; apply Bool.eq_false_iff.mpr; intro eq
      exact h (by congr 1; exact of_decide_eq_true eq)
    simp [diff other]

/-- A pending free in one thread cannot retire the cell at which another
thread is suspended on a load. Both controls are inspected before either steps. -/
theorem cleanup_disjoint_from_read (typed : Typed [] ⟨0⟩ program .data)
    (run : Host.Prefix ⟨Host.initial program,[],[]⟩ m) (different : tid ≠ uid)
    (writer : m.machine.world.threads.lookup tid = some t) (reader : m.machine.world.threads.lookup uid = some u)
    (free : t.control = .eval (.free (.val (.lit (.ptr p)))))
    (read : u.control = .eval (.load (.val (.lit (.ptr q)))))
    (block : m.machine.world.state.blocks.lookup ⟨p⟩ = some n) :
    ¬(p ≤ q ∧ q < p+n) := by
  obtain ⟨rs,safe,_⟩ := direct_invariant typed run
  obtain ⟨_,ht,_⟩ := (safe.tasks _ _ writer).1
  obtain ⟨_,hu,_⟩ := (safe.tasks _ _ reader).1
  rw [free] at ht; rw [read] at hu
  intro inside
  have freed := typed_accesses ht safe.arena ⟨.raw q,.deallocate⟩ (by
    simpa only [Race.accesses,block,Option.getD_some] using rawCell_mem inside)
  have loaded := typed_accesses hu safe.arena ⟨.raw q,.read⟩ (.head _)
  have no := exclusive (rs := rs) safe.arena freed loaded different
  simp [Race.conflicts,Race.overlaps] at no

/-- Every raw-machine prefix of an ownership-typed source term is race free.
This theorem executes the fully expanded expression, including its CEK frames. -/
theorem direct_raceFree (typed : Typed [] ⟨0⟩ program .data)
    (run : Host.Prefix ⟨Host.initial program,[],[]⟩ m) (last : m.history = e::past) :
    verdict past e = none := by
  obtain ⟨rs,safe,history⟩ := direct_invariant typed run
  have ok : ¬Race.Races false past e := by
    rintro ⟨p,hp,ne,_,a,ha,b,hb,hit⟩
    have clear := exclusive safe.arena (history p (last ▸ .tail _ hp) _ ha)
      (history e (last ▸ .head _) _ hb) ne
    rw [clear] at hit; contradiction
  cases detected : Race.detect false past e with
  | none => simp [verdict,detected]
  | some err => exact False.elim (ok ((Race.detect_correct _ _).mp (by simp [detected])))

end Cjr.Webview.Direct

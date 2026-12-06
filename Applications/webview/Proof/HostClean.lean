import ShellMachine
import Linked

namespace Cjr.Webview.Shell
open Concurrent

private theorem request_resolve (h : Host.request t = .resolve name) (good : ThreadOK t) :
    nameOK name = true := by
  unfold Host.request at h
  split at h <;> cases h
  obtain ⟨hc,_,_⟩ := good
  simpa [*] using hc

private theorem request_invoke (h : Host.request t = .invoke tag args) (good : ThreadOK t) :
    nameOK tag = true := by
  unfold Host.request at h
  split at h <;> cases h
  obtain ⟨hc,_,_⟩ := good
  simp_all [ctrl,expr,value]

private theorem noncopy (h : Host.Op.names.find? (fun (n,_) => tag == "$webview:" ++ n) = some (name,op))
    (ok : nameOK tag) : op ≠ .utf8 := by
  rintro rfl
  have mem := List.mem_of_find?_eq_some h
  have eq := List.find?_some h
  simp [Host.Op.names] at mem
  subst name
  simp at eq
  subst tag
  contradiction

private theorem stepCore_ok (h : Host.stepCore m tid = some (n,a)) (good : WorldOK m.world) : WorldOK n.world := by
  simp only [Host.stepCore,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨w,hw,rfl,rfl⟩ := h
  exact world_step (step_sound hw) good

theorem host_ok (h : Host.transition m tid i = some (n,a)) (good : WorldOK m.world) : WorldOK n.world := by
  simp only [Host.transition,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,t,ht,h⟩ := h
  have tok := good.threads _ _ ht
  split at h
  · rename_i name req
    obtain ⟨op,known,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine put_ok good ⟨?_,tok.2⟩
    have ok := request_resolve req tok
    simp [Host.token,ctrl,expr,value,nameOK] at ok ⊢
    constructor
    · intro eq
      have lengths := congrArg String.length eq
      simp [String.length_append] at lengths
      change 9 + name.length = 6 at lengths
      omega
    · intro eq
      apply ok.1
      cases name with | mk cs => exact congrArg String.mk (congrArg (fun (s : String) => s.toList.drop 9) eq)
  · rename_i tag args req
    split at h
    · rename_i name op found
      obtain ⟨⟨r,s⟩,call,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have safe := noncopy found (request_invoke req tok)
      simp only [Host.dispatch,if_neg safe,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at call
      obtain ⟨⟨reply,_⟩,_,rfl,rfl⟩ := call
      exact put_ok good ⟨by cases reply <;> rfl,tok.2⟩
    · exact stepCore_ok h good
  · exact stepCore_ok h good

theorem host_frame (h : Host.transition m tid i = some (n,a)) (good : WorldOK m.world) :
    HeapFrame m.world.state n.world.state := by
  have ordinary {out eff} (hh : Host.stepCore m tid = some (out,eff)) :
      HeapFrame m.world.state out.world.state := by
    obtain ⟨w,step,hh⟩ := Option.bind_eq_some_iff.mp hh
    cases hh; exact world_frame (step_sound step) good
  simp only [Host.transition,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,t,_,h⟩ := h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact ⟨rfl,rfl,Int.le_refl _⟩
  · split at h
    · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact ⟨rfl,rfl,Int.le_refl _⟩
    · exact ordinary h
  · exact ordinary h

def Own (tid : ThreadId) (a : Race.Access) : Prop := ∃ k i, a.cell = .stack tid k i

theorem accesses_own (he : expr e) : ∀ a ∈ Race.accesses tid s e, Own tid a := by
  unfold Race.accesses
  split <;> simp_all [expr,Own]

theorem event_own (good : WorldOK m.world) (h : Host.event m tid index = some ev) :
    ∀ a ∈ ev.accesses, Own tid a := by
  obtain ⟨t,lookup,h⟩ := Option.bind_eq_some_iff.mp h
  have hc := (good.threads _ _ lookup).1
  unfold eventFor at h
  split at h
  case h_1 | h_2 =>
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; simp
  case h_3 | h_4 => cases h; simp
  case h_5 | h_6 => split at h <;> cases h <;> simp
  case h_7 => cases h; simp [Own]
  case h_8 => simp_all [ctrl,expr]
  case h_9 =>
    dsimp only at h
    split at h <;> cases h
    exact accesses_own (by simpa [*] using hc)
  case h_10 => cases h

end Cjr.Webview.Shell

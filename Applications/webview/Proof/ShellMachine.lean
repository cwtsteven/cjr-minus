import Shell
import Cjr.Concurrent.Properties

namespace Cjr.Webview.Shell
open Concurrent Exceptions

def comp : Completion → Bool
  | .returned v => value v
  | .raised _ => true

def ctrl : Control → Bool
  | .eval e => expr e
  | .complete x => comp x

def cleanup : Option Expr → Bool
  | none => true
  | some e => expr e

def frame : Frame → Bool
  | .ordinary k => context k
  | .handler [] e | .ensure e => cleanup e
  | .finally c => comp c
  | _ => false

def ThreadOK (t : Thread) := ctrl t.control = true ∧ t.frames.all frame = true ∧ StackOK t.stack
def ConfigOK (c : Config) := ctrl c.control = true ∧ c.frames.all frame = true ∧ StackOK c.state.stack

theorem clean_ok (hc : comp c) (hk : cleanup k) (hf : fs.all frame) (hs : StackOK s.stack) :
    ConfigOK (clean c k fs s) := by
  cases k <;> simp_all [ConfigOK,clean,ctrl,frame,cleanup]

theorem local_ok (step : Exceptions.Step a b) (good : ConfigOK a) : ConfigOK b := by
  obtain ⟨hc,hf,hs⟩ := good
  cases step with
  | value => exact ⟨hc,hf,hs⟩
  | newException | throwOperand | raise | throwRaised => simp [ctrl,comp,expr,frame] at hc hf
  | enterTry _ _ =>
    -- The admitted fragment has unconditional finally and no catch clauses.
    cases ‹List Catch› <;> cases ‹Option Expr› <;> simp_all [ConfigOK,ctrl,expr,frame,cleanup]
  | core h =>
    obtain ⟨h',h''⟩ := (base_clean h hc hs).1
    exact ⟨h',hf,h''⟩
  | decompose parts =>
    obtain ⟨hr,hk⟩ := split_clean hc parts
    refine ⟨hr,?_,hs⟩
    simpa [List.all_append,List.all_cons,List.all_reverse,List.all_map,
      Function.comp_def,frame,List.all_eq_true] using
        And.intro (fun k mem => hk k (.tail _ mem)) (And.intro (hk _ (.head _)) (List.all_eq_true.mp hf))
  | resume =>
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨by rw [show ctrl (.eval (fillItem _ _)) = expr (fillItem _ _) from rfl,fill_clean]
              exact Bool.and_eq_true_iff.mpr ⟨hk,hc⟩,rest,hs⟩
  | unwind =>
    obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp hf
    refine ⟨rfl,rest,?_⟩
    cases ‹CtxItem› <;> first | exact hs | exact hs.erase
  | tryReturn | uncaught | ensure =>
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp hf
    first | exact clean_ok hc hk rest hs
          | (cases ‹List Catch› <;> first | exact clean_ok hc hk rest hs | contradiction)
  | caught _ found =>
    obtain ⟨hk,_⟩ := Bool.and_eq_true_iff.mp hf
    cases ‹List Catch› <;> first | contradiction | simp [select] at found
  | finallyReturn => exact ⟨(Bool.and_eq_true_iff.mp hf).1,(Bool.and_eq_true_iff.mp hf).2,hs⟩
  | finallyRaise => exact ⟨rfl,(Bool.and_eq_true_iff.mp hf).2,hs⟩

theorem local_frame (step : Exceptions.Step a b) (good : ConfigOK a) : HeapFrame a.state b.state := by
  cases step with
  | core h => exact (base_clean h good.1 good.2.2).2
  | unwind => cases ‹CtxItem› <;> exact ⟨rfl,rfl,Int.le_refl _⟩
  | tryReturn | uncaught | ensure => cases ‹Option Expr› <;> exact ⟨rfl,rfl,Int.le_refl _⟩
  | _ => exact ⟨rfl,rfl,Int.le_refl _⟩

structure WorldOK (w : World) : Prop where
  threads : ∀ t u, w.threads.lookup t = some u → ThreadOK u
  futures : ∀ f u, w.futures.lookup f = some u → ∀ c, u.result = some c → comp c = true

private theorem inserted [DecidableEq K] {m : FMap K V} {P : V → Prop}
    (old : ∀ k v, m.lookup k = some v → P v) (new : P v) :
    ∀ l u, (m.insert k v).lookup l = some u → P u := by
  intro l u h
  by_cases eq : l = k
  · subst l; simp at h; simpa [← h]
  · exact old _ _ (by simpa [FMap.lookup_insert_ne _ _ _ _ eq] using h)

theorem put_ok (good : WorldOK w) (ht : ThreadOK t) : WorldOK (putThread w tid t) :=
  ⟨inserted good.threads ht, good.futures⟩

theorem world_step (step : Concurrent.Step w z) (good : WorldOK w) : WorldOK z := by
  cases step with
  | thread _ lookup one =>
    have ht := good.threads _ _ lookup
    obtain ⟨hc,hf,hs⟩ := ht
    cases one with
    | «local» _ reduction =>
      obtain ⟨c,f,s⟩ := local_ok reduction ⟨hc,hf,hs⟩
      exact ⟨inserted good.threads ⟨c,f,s⟩,good.futures⟩
    | spawn _ eq _ _ =>
      simp [eq,ctrl,expr] at hc
      exact ⟨inserted (inserted good.threads ⟨rfl,hf,hs⟩) ⟨hc,rfl,by intro k v h; cases h⟩,
             inserted good.futures (by intro c h; cases h)⟩
    | block | retryLock | waitLock => exact put_ok good ⟨hc,hf,hs⟩
    | wake _ f | get _ _ f => exact put_ok good ⟨good.futures _ _ f _ rfl,hf,hs⟩
    | publish _ eq _ _ _ =>
      rw [eq] at hc
      exact ⟨inserted good.threads ⟨eq ▸ hc,hf,hs⟩,inserted good.futures (by
        intro c h; cases h; exact hc)⟩
    | newMutex _ eq _ | lock _ eq _ _ | unlock _ eq _ _ | illegalUnlock _ eq _ _ =>
      simp [eq,ctrl,expr] at hc

theorem world_frame (step : Concurrent.Step w z) (good : WorldOK w) : HeapFrame w.state z.state := by
  cases step with
  | thread _ lookup one =>
    cases one with
    | «local» _ r =>
      have ok := good.threads _ _ lookup
      have keep := local_frame r ⟨ok.1,ok.2.1,ok.2.2⟩
      exact ⟨keep.raw,keep.blocks,keep.next⟩
    | _ => exact ⟨rfl,rfl,Int.le_refl _⟩

end Cjr.Webview.Shell

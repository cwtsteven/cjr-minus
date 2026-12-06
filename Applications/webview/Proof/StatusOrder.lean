import ViewProtocol

namespace Cjr.Webview.Protocol
open Delivery

def captionAt (id : Int) : List Widget → Option Val
  | [] => none
  | w :: ws => if w.id = id then some w.caption else captionAt id ws

private theorem caption_append (found : captionAt k ws = some c) :
    captionAt k (ws ++ more) = some c := by
  induction ws with
  | nil => cases found
  | cons w ws ih =>
    simp only [List.cons_append,captionAt] at *
    split at found <;> simp_all

private theorem caption_modify {f : Widget → Option Widget}
    (keeps : ∀ w w', w.id = target → f w = some w' →
      w'.id = w.id ∧ (w.id = k → w'.caption = w.caption))
    (done : modify target f ws = some ws') : captionAt k ws' = captionAt k ws := by
  induction ws generalizing ws' with
  | nil => cases done
  | cons w ws ih =>
    by_cases hit : w.id = target
    · simp only [modify,hit,if_true] at done
      cases edit : f w with
      | none => simp [edit] at done
      | some w' =>
        simp [edit] at done
        subst ws'
        obtain ⟨same,caption⟩ := keeps w w' hit edit
        simp only [captionAt,same]
        split <;> simp_all
    · simp only [modify,hit,if_false] at done
      cases edit : modify target f ws with
      | none => simp [edit] at done
      | some tail =>
        simp [edit] at done
        subst ws'
        simp [captionAt,ih edit]

def writesCaption (k : Int) : Action → Prop
  | .edit (.text target _) => target = k
  | _ => False

private theorem edit_preserves (found : captionAt k ws = some c)
    (safe : ¬writesCaption k (.edit m)) (done : applyMutation ws m = some ws') :
    captionAt k ws' = some c := by
  cases m with
  | add w =>
    simp only [applyMutation] at done
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp done
    cases kind : w.kind <;> simp only [kind] at rest
    all_goals
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact caption_append found
  | text target cap =>
    rw [caption_modify (f := fun w => some {w with caption := cap}) _ done]
    · exact found
    · intro w w' hit ok
      cases ok
      exact ⟨rfl,fun h => False.elim (safe (hit.symm.trans h))⟩
  | enable target b =>
    rw [caption_modify _ done]
    · exact found
    · intro w w' _ ok; cases ok; exact ⟨rfl,fun _ => rfl⟩
  | value target val =>
    rw [caption_modify _ done]
    · exact found
    · intro w w' _ ok
      cases kind : w.kind <;> simp only [kind] at ok
      all_goals try contradiction
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨rfl,fun _ => rfl⟩

private theorem form_preserves (found : captionAt k ws = some c)
    (done : submit ws p = some ws') : captionAt k ws' = some c := by
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
  cases p <;> cases kind : w.kind <;> simp only [kind] at out
  all_goals first | contradiction | (cases out; exact found) |
    exact edit_preserves found (m := .value _ _) (by simp [writesCaption]) out

theorem caption_step (found : captionAt k v.widgets = some c) (safe : ¬writesCaption k a) :
    captionAt k (change v a).widgets = some c := by
  cases a <;> simp_all [change,commit]
  case edit m =>
    split <;> first | assumption | exact edit_preserves found safe ‹_›
  case form p =>
    split <;> try assumption
    split <;> first | assumption | exact form_preserves found ‹_›
  case close => split <;> exact found

/-- Once a status is published, every later capture of the open view still
contains it until a setter explicitly targets that status. Other controls,
other threads, browser input and arbitrary stream delays may intervene. -/
theorem status_until_next_write (a : Nat → Action) (h : i ≤ j)
    (published : captionAt k (run a i).view.widgets = some c)
    (ownership : ∀ n, i ≤ n → n < j → ¬writesCaption k (a n)) :
    captionAt k (run a j).view.widgets = some c := by
  induction h with
  | refl => exact published
  | step h ih =>
    apply caption_step (ih (fun n hn lt => ownership n hn (by omega))) (ownership _ h (by omega))

end Cjr.Webview.Protocol

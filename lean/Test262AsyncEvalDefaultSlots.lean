import Test262AsyncEvalDefaultScope

/-!
Initialization of preceding parameters preserves the still uninitialized slots of the current and all later parameters. Every admitted declaration collision uses name presence, independent of the initialization state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open AsyncEvalParams (Frame Slot reserve install assignSlot)

theorem lookup_reserved {x : String} {xs : List String} (h : x ∈ xs) :
    AsyncEvalParams.lookup x (reserve xs) = some .uninitialized := by
  induction xs with
  | nil => cases h
  | cons y more ih =>
    change AsyncEvalParams.lookup x ((y,.uninitialized) :: reserve more) = _
    rw [AsyncEvalParams.lookup]
    split
    · rfl
    · rename_i ne
      cases h with
      | head => exact False.elim (ne rfl)
      | tail _ later => exact ih later

theorem unrelated (slots : Frame) {x y : String} (ne : y ≠ x) :
    AsyncEvalParams.lookup x (assignSlot y slots) = AsyncEvalParams.lookup x slots := by
  induction slots with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨z,v⟩ := pair
    rw [assignSlot,AsyncEvalParams.lookup]
    by_cases eq : z = y
    · subst z
      rw [ite_eq_left rfl,AsyncEvalParams.lookup,ite_eq_right ne,ite_eq_right ne]
    · rw [ite_eq_right eq,AsyncEvalParams.lookup,ih]

theorem unchanged (slots : Frame) (xs : List String) {x : String} (h : x ∉ xs) :
    AsyncEvalParams.lookup x (fillSlots xs slots) = AsyncEvalParams.lookup x slots := by
  induction xs generalizing slots with
  | nil => rfl
  | cons y ys ih =>
    have ne : y ≠ x := by intro e; subst y; exact h (.head _)
    rw [fillSlots,ih _ (fun mem => h (.tail _ mem)),unrelated _ ne]

theorem disjoint {a b : List String} (unique : (a ++ b).Nodup) {x : String} (h : x ∈ b) :
    x ∉ a := by
  induction a with
  | nil => intro bad; cases bad
  | cons y ys ih =>
    cases unique with
    | cons ne rest =>
      intro earlier
      cases earlier with
      | head => exact ne _ (List.mem_append_right _ h) rfl
      | tail _ hi => exact ih rest hi

theorem reserved_before_eval {f : Callable} {x : String}
    (unique : f.names.Nodup) (member : x ∈ f.current :: f.later) (ok : x ≠ "arguments") :
    AsyncEvalParams.lookup x f.frame = some .uninitialized := by
  have fresh : x ∉ f.before := disjoint unique member
  have hit : x ∈ f.names := List.mem_append_right _ member
  rw [Callable.frame,unchanged _ _ fresh,Callable.initial]
  split
  · exact lookup_reserved hit
  · unfold install
    split
    · rw [AsyncEvalParams.lookup,ite_eq_right (Ne.symm ok)]
      exact lookup_reserved hit
    · exact lookup_reserved hit

end JsProof.Test262.AsyncEvalDefault

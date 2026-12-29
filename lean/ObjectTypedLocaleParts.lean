import ObjectTypedLocale

/-!
If the complete result fits, each separator prefix and element suffix
also fits. The executable join traversal can therefore be reconstructed
from a sequence of ordered Gets and calls. This implication is useful
when a locale is supplied by the host and the result has no fixed text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Locale
open Values

open ArrayJoin (Picks Visits Plan render)

theorem prefix_length (sep : Text) (k : Nat) (a : Text) (parts : List Text) :
    a.length ≤ (render sep k a parts).length := by
  induction parts generalizing k a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [render]
    apply Nat.le_trans _ (ih _ _)
    rw [List.length_append]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    split
    · exact Nat.le_refl _
    · rw [List.length_append];exact Nat.le_add_right _ _

variable {S : Type} {steps : ArrayJoin.Ops S} {h t : Heap S} {k : Nat}
  {parts : List Text} {sep a : Text} {p : Plan}

theorem formed (picks : Picks steps p.source h k parts t)
    (size : p.length = k + parts.length)
    (room : (render p.separator k a parts).length ≤ 9007199254740991) :
    Visits steps p h k a (.normal (render p.separator k a parts),t) parts.length := by
  induction picks generalizing a with
  | done => exact .done (Nat.not_lt.mpr (Nat.le_of_eq size))
  | @more h k u v t x xs w get element _ ih =>
    let front := if k = 0 then a else a ++ p.separator
    have fit : (front ++ x).length ≤ 9007199254740991 :=
      Nat.le_trans (prefix_length _ (k+1) (front ++ x) xs) room
    rw [List.length_append] at fit
    have head : ArrayJoin.lead p k a = some front := by
      have first : front.length ≤ 9007199254740991 :=
        Nat.le_trans (Nat.le_add_right _ _) fit
      cases k with
      | zero => rfl
      | succ k =>
        change (a ++ p.separator).length ≤ _ at first
        rw [List.length_append] at first
        exact ArrayJoin.append_iff.mpr ⟨first,rfl⟩
    have left : p.length = k+1+xs.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact size
    exact .more (by rw [left];exact Nat.le_add_right _ _)
      (ArrayJoin.advance_iff.mpr ⟨front,x,head,
        ArrayJoin.read_normal.mpr ⟨_,_,get,element⟩,ArrayJoin.append_iff.mpr ⟨fit,rfl⟩⟩)
      (ih left room)

theorem from_pieces {ops : Ops S} {w : Witness} {args : List Value}
    (size : w.length = some parts.length)
    (picks : Picks (ops.adapt args) w.id h 0 parts t)
    (room : (render sep 0 [] parts).length ≤ 9007199254740991) :
    Ran ops w h sep args (.normal (render sep 0 [] parts),t) parts.length :=
  .valid size (formed picks (Nat.zero_add _).symm room)

end JsProof.Objects.TypedArrays.Locale

import ObjectIteratorIndexedStep
import ObjectTypedArray

/-!
ECMA-262 (2025) §§23.1.5.1, 10.4.5.10–14 and (2026) §23.1.5.2.1.
An open Array iterator observes a fresh TypedArray witness on each
request, including the request just beyond the last element. The
ordinary property "length" is never consulted. Out-of-bounds is an
explicit TypeError, separate from a failed fragment read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}


open TypedArrays (Witness)

abbrev Cells := Nat → Option Value

def fromView (proto : Layout) (wt : Witness) (cells : Cells) : Ops S where
  proto := proto
  length w a := if a = wt.id then wt.length.map (·,w) else none
  element w a n := if a = wt.id then (cells n).map (·,w) else none

/-- Only the completion and successful continuation are projected.
The 2025 generator and 2026 iterator have different state after an
abrupt completion, so this operation does not prescribe a retry. -/
def viewNext (p : Layout) (wt : Witness) (cells : Cells) (w : World S) :
    Option (Objects.Completion (Answer S)) :=
  match w.cursor.source with
  | none => some (.normal (finish p w))
  | some a =>
    if a = wt.id then
      if wt.outOfBounds then some .typeError
      else (next (fromView p wt cells) w).map .normal
    else none

variable {p : Layout} {wt : Witness} {cells : Cells} {w : World S} {out : Answer S}

theorem view_error : viewNext p wt cells w = some .typeError ↔
    w.cursor.source = some wt.id ∧ wt.outOfBounds = true := by
  constructor
  · intro ok
    unfold viewNext at ok
    cases src : w.cursor.source <;> rw [src] at ok
    · cases ok
    dsimp only at ok
    split at ok
    next same =>
      split at ok
      next bad => exact ⟨congrArg some same,bad⟩
      · cases e : next (fromView p wt cells) w <;> rw [e] at ok <;> cases ok
    · cases ok
  · rintro ⟨src,bad⟩
    rw [viewNext,src]
    dsimp only
    rw [ite_eq_left rfl,ite_eq_left bad]

theorem view_normal (src : w.cursor.source = some wt.id)
    (valid : wt.outOfBounds = false) :
    viewNext p wt cells w = some (.normal out) ↔ Step (fromView p wt cells) w out := by
  rw [viewNext,src]
  dsimp only
  rw [ite_eq_left rfl,valid,← step_iff]
  constructor
  · intro ok
    cases e : next (fromView p wt cells) w <;> rw [e] at ok <;> cases ok
    rfl
  · intro ok; rw [ok]; rfl

theorem view_closed (src : w.cursor.source = none) (p : Layout) (wt : Witness)
    (cells : Cells) :
    viewNext p wt cells w = some (.normal (finish p w)) := by
  rw [viewNext,src]

theorem view_measured {len : Nat} (size : wt.length = some len) :
    (fromView p wt cells).length w wt.id = some (len,w) := by
  dsimp only [fromView]
  rw [ite_eq_left rfl,size]
  rfl

theorem view_valid {len : Nat} (size : wt.length = some len) : wt.outOfBounds = false := by
  cases bad : wt.outOfBounds with
  | false => rfl
  | true => cases size.symm.trans (TypedArrays.out_of_bounds bad).1

theorem view_first_key (h : Heap S) (p : Layout) (cells : Cells) {len : Nat}
    (size : wt.length = some len) (positive : 0 < len) (bound : len ≤ ArraySearch.limit) :
    let w := start h wt.id .key
    let result := emit p (advance w 0) (number 0) false
    viewNext p wt cells w = some (.normal result) ∧
    IteratorResult.Created h p.object (number 0) false result.1 result.2.heap ∧
    result.2.cursor.source = some wt.id ∧ result.2.cursor.index = 1 :=
  ⟨(view_normal rfl (view_valid size)).mpr
    (key_effect rfl rfl (view_measured size) positive bound),
    IteratorResult.created _ _ _ _,rfl,rfl⟩

theorem view_after_detach (src : w.cursor.source = some wt.id)
    (p : Layout) (cells : Cells) :
    viewNext p {wt with capacity := .detached} cells w = some .typeError :=
  view_error.mpr ⟨src,rfl⟩

end Indexed

end JsProof.Objects.Iteration

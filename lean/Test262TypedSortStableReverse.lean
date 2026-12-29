import Test262TypedSortStableInput

/-!
Array.prototype.reverse on a dense writable ordinary array interchanges
the existing low and high entries before the next pair. No user
operations intervene on the fresh array of integer data descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects


namespace SourceArray

inductive Swaps : List Nat → List Nat → Prop where
  | empty : Swaps [] []
  | center : Swaps [x] [x]
  | swap : Swaps xs ys → Swaps (x::(xs ++ [y])) (y::(ys ++ [x]))

theorem mirrored (xs : List Nat) : Swaps xs xs.reverse := by
  suffices ∀ n, xs.length ≤ n → Swaps xs xs.reverse from this _ (Nat.le_refl _)
  intro n
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => intro _;exact .empty
    | cons x xs => intro bad;cases bad
  | succ n ih =>
    intro bound
    cases xs with
    | nil => exact .empty
    | cons x xs =>
      have small := Nat.le_of_succ_le_succ bound
      cases tail : xs.reverse with
      | nil =>
        have eq : xs = [] := (List.reverse_reverse _).symm.trans (congrArg List.reverse tail)
        rw [eq];exact .center
      | cons y ys =>
        have eq : xs = ys.reverse ++ [y] := by
          rw [← List.reverse_cons]
          exact (List.reverse_reverse _).symm.trans (congrArg List.reverse tail)
        have fit : ys.reverse.length ≤ n := by
          have len := congrArg List.length tail
          rw [List.length_reverse,List.length_cons] at len
          rw [List.length_reverse]
          rw [len] at small
          exact Nat.le_trans (Nat.le_succ _) small
        rw [List.reverse_cons,tail,List.cons_append,eq]
        have done := ih ys.reverse fit
        rw [List.reverse_reverse] at done
        exact .swap done

theorem reversed (n : Nat) : Swaps (ascending n) (descending n) := by
  have done := mirrored (ascending n)
  rw [ascending,List.reverse_reverse] at done
  exact done

end SourceArray
end JsProof.Test262.TypedSortStable

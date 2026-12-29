import ObjectTemporalExactDate

/-!
No enumeration over calendar years is needed. Once a year-month
candidate surpasses the target, every strictly later candidate in the
same direction does too. Conversely every candidate before the chosen
one is admissible. This compares day numbers before constraining them.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Exact
open Rounding (Civil orient toward)
open Options (Measure)

variable {back : Bool} {a t : Civil} {n k width : Int}

theorem farther (more : later back k n = true) (crossed : past back a t n = true) :
    past back a t k = true := by
  unfold past at crossed ⊢
  apply (iff_of_eq (Bool.or_eq_true _ _)).mpr
  left
  cases back
  · have lt : n < k := of_decide_eq_true more
    have further := Int.add_lt_add_left lt a.index
    cases (iff_of_eq (Bool.or_eq_true _ _)).mp crossed with
    | inl h =>
      have prior : t.index < a.index + n := of_decide_eq_true h
      exact decide_eq_true (Int.lt_trans prior further)
    | inr h =>
      have same := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      rw [same] at further
      exact decide_eq_true further
  · have lt : k < n := of_decide_eq_true more
    have further := Int.add_lt_add_left lt a.index
    cases (iff_of_eq (Bool.or_eq_true _ _)).mp crossed with
    | inl h =>
      have prior : a.index + n < t.index := of_decide_eq_true h
      exact decide_eq_true (Int.lt_trans further prior)
    | inr h =>
      have same := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      rw [same] at further
      exact decide_eq_true further

theorem Boundary.earlier (b : Boundary back a t n width)
    (lt : later back n k = true) : past back a t k = false := by
  cases h : past back a t k with
  | false => rfl
  | true =>
    have bad := farther lt h
    rw [b.allowed] at bad
    cases bad

theorem Boundary.beyond (b : Boundary back a t n width)
    (lt : later back k (n + orient back width) = true) : past back a t k = true :=
  farther lt b.next

end JsProof.Objects.Temporal.Exact

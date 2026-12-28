import ObjectTemporalRoundInterval

/-!
Exact endpoints, nearest ties and the reversal law for since.
The reversal law applies to signed differences only.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

variable {k x y q : Int} {m : Mode} {r : Rule}

theorem exact_multiple (r : Rule) (q : Int) (ok : 0 < k) :
    rounded r (q*k) k = q*k := by
  unfold rounded
  rw [Int.mul_ediv_cancel q (Int.ne_of_gt ok)]
  have hit : q*k % k = 0 := by rw [Int.mul_comm,Int.mul_emod_right]
  dsimp only
  rw [hit]
  rfl

theorem multiples (r : Rule) (x k : Int) : ∃ q, rounded r x k = q*k :=
  ⟨r.choose (x/k) (x%k) (k - x%k),rfl⟩

theorem idempotent (r s : Rule) (x : Int) (ok : 0 < k) :
    rounded r (rounded s x k) k = rounded s x k := by
  obtain ⟨q,e⟩ := multiples s x k
  rw [e,exact_multiple r q ok]

theorem tie (a q : Int) (pos : 0 < a) :
    Rule.nearDown.choose q a a = q ∧ Rule.nearUp.choose q a a = q+1 ∧
    Rule.nearEven.choose q a a = (if q%2 = 0 then q else q+1) := by
  simp only [Rule.choose,Int.ne_of_gt pos,Int.lt_irrefl,ite_false,and_self]

theorem closer_left {a b : Int} (small : a < b) (q : Int) :
    Rule.nearDown.choose q a b = q ∧ Rule.nearUp.choose q a b = q ∧
    Rule.nearEven.choose q a b = q := by
  simp only [Rule.choose,small,Int.not_lt.mpr (Int.le_of_lt small),ite_false,ite_true,ite_self,and_self]

theorem closer_right {a b : Int} (small : b < a) (ok : 0 ≤ b) (q : Int) :
    Rule.nearDown.choose q a b = q+1 ∧ Rule.nearUp.choose q a b = q+1 ∧
    Rule.nearEven.choose q a b = q+1 := by
  simp only [Rule.choose,Int.ne_of_gt (Int.lt_of_le_of_lt ok small),small,
    Int.not_lt.mpr (Int.le_of_lt small),ite_false,ite_true,and_self]

inductive Difference (m : Mode) (x k y : Int) : Prop where
  | forward (ok : 0 ≤ x) (choice : Chosen (m.unsigned false) x k y)
  | backward (ok : x < 0) (choice : Chosen (m.unsigned true) (-x) k (-y))

theorem signed_iff (ok : 0 < k) : signed m x k = y ↔ Difference m x k y := by
  constructor
  · intro e
    subst y
    unfold signed
    split
    · next neg =>
      apply Difference.backward neg
      rw [Int.neg_neg]
      exact (rounded_iff ok).mp rfl
    · next pos => exact .forward (Int.not_lt.mp pos) ((rounded_iff ok).mp rfl)
  · intro d
    unfold signed
    cases d with
    | forward h a => rw [ite_eq_right (Int.not_lt.mpr h), (rounded_iff ok).mpr a]
    | backward h a => rw [ite_eq_left h, (rounded_iff ok).mpr a, Int.neg_neg]

theorem signed_zero (m : Mode) (ok : 0 < k) : signed m 0 k = 0 := by
  have hit := exact_multiple (m.unsigned false) 0 ok
  rw [Int.zero_mul] at hit
  exact hit

theorem reverse_difference (m : Mode) (x : Int) (ok : 0 < k) :
    -signed m.reverse (-x) k = signed m x k := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · have pos : 0 ≤ -x := Int.neg_nonneg.mpr (Int.le_of_lt h)
    rw [signed,ite_eq_right (Int.not_lt.mpr pos),reversed,signed,ite_eq_left h]
    rfl
  · rw [h,Int.neg_zero,signed_zero _ ok,signed_zero _ ok,Int.neg_zero]
  · rw [signed,ite_eq_left (Int.neg_neg_of_pos h),reversed,Int.neg_neg,Int.neg_neg,
        signed,ite_eq_right (Int.not_lt.mpr (Int.le_of_lt h))]
    rfl

end JsProof.Objects.Temporal.Rounding

import ObjectTemporalYear

/-!
Elementary integer differences. The only carry in advancing a repeated
interval by a positive width at most the divisor is the residue crossing
the beginning of the next period. This works for negative years too.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

theorem cross (a b c d : Int) : a + b + (c+d) = a+c+(b+d) := by
  rw [← Int.add_assoc,Int.add_right_comm a b c,Int.add_assoc]

theorem add_delta (a b c d : Int) : a + b - (c+d) = a-c+(b-d) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  exact cross ..

theorem sub_delta (a b c d : Int) : a - b - (c-d) = a-c-(b-d) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  exact cross ..

theorem straight (a b : Int) : a + b - a = b := by
  rw [Int.add_comm,Int.add_sub_cancel]

theorem shift (a b c : Int) : a - b + c = a+c-b := by
  simp only [Int.sub_eq_add_neg]
  exact Int.add_right_comm ..

theorem carry (x : Int) {w p : Int} (pos : 0 < w) (small : w ≤ p) :
    x / p - (x - w) / p = if x % p < w then 1 else 0 := by
  have hp := Int.lt_of_lt_of_le pos small
  have nz := Int.ne_of_gt hp
  have nn := Int.emod_nonneg x nz
  have split := Int.add_mul_ediv_right (x%p-w) (x/p) nz
  rw [shift,Int.emod_add_ediv_mul] at split
  rw [split, Int.add_comm ((x%p-w)/p), ← Int.sub_sub, Int.sub_self]
  split
  next low =>
    have neg := Int.sub_lt_iff.mpr (show x%p < 0+w by rw [Int.zero_add];exact low)
    have size : -(x%p-w) ≤ p := by
      rw [Int.neg_sub]
      exact Int.le_trans (Int.sub_le_self _ nn) small
    have bottom : -1*p ≤ x%p - w := by
      have s := Int.neg_le_neg size
      rw [Int.neg_neg] at s
      rw [Int.neg_mul,Int.one_mul]
      exact s
    have top : (x%p-w) / p < 0 := (Int.ediv_lt_iff_lt_mul hp).mpr
      (by rw [Int.zero_mul];exact neg)
    have edge : (x%p-w) / p = -1 := Int.le_antisymm
      (Int.le_of_lt_add_one top) ((Int.le_ediv_iff_mul_le hp).mpr bottom)
    rw [edge];rfl
  next high =>
    have nonneg := Int.sub_nonneg.mpr (Int.le_of_not_gt high)
    have lt := Int.lt_trans (Int.sub_lt_self (x%p) pos) (Int.emod_lt_of_pos x hp)
    rw [Int.ediv_eq_zero_of_lt nonneg lt];rfl

theorem crossed (x : Int) {p : Int} (hp : 0 < p) :
    x / p - (x - 1) / p = if x % p = 0 then 1 else 0 := by
  have low : x % p < 1 ↔ x % p = 0 := by
    constructor
    · intro h
      exact Int.le_antisymm (Int.le_of_lt_add_one h) (Int.emod_nonneg x (Int.ne_of_gt hp))
    · intro h;rw [h];decide
  rw [carry x (w := 1) (by decide) hp]
  simp only [low]

end JsProof.Objects.Temporal.CalendarYear

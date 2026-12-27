import Test262NumberFormatRound

/-!
Locations on the integer grid have unit 10^(-1074). Every binary64
magnitude is exact here. Compare with every competing coefficient and
integer power, even powers below this grid. A rival c*10^(p-s-1074)
uses the common denominator 10^s. Scaling both the candidate and the
input keeps this comparison exact.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
/-- Number of digits after the leading digit, before layout. -/
def Significant (x f : Nat) (r : Pair) : Prop :=
  atOrder r.coefficient f ∧
    ∀ c p s, atOrder c f → Prefer (x*10^s) (r.amount*10^s) (c*10^p)

def carry (n q f : Nat) : Pair :=
  if n = 10^(f+1) then ⟨10^f,q+1⟩ else ⟨n,q⟩

def significant (m f : Nat) : Pair :=
  let x := exactValue m
  let q := order x - f
  carry (round x (10^q)) q f

variable {x m q f n c p s : Nat} {r u : Pair}

theorem carry_amount (n q f : Nat) : (carry n q f).amount = n * 10^q := by
  unfold carry
  split
  next hit =>
    change 10^f * 10^(q+1) = _
    rw [hit,← Nat.pow_add,← Nat.pow_add,Nat.add_assoc,Nat.add_comm 1]
  rfl

theorem carry_size (lo : 10^f ≤ n) (hi : n ≤ 10^(f+1)) (q : Nat) :
    atOrder (carry n q f).coefficient f := by
  unfold carry
  split
  · refine ⟨Nat.le_refl _,?_⟩
    change 10^f < 10^(f+1)
    rw [Nat.pow_succ]
    have up := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 10) (ten_pos f)
    rw [Nat.mul_one] at up
    exact up
  next ne => exact ⟨lo,(Nat.eq_or_lt_of_le hi).resolve_left ne⟩

theorem scaled_order (size : atOrder x (f+q)) :
    10^f * 10^q ≤ x ∧ x < 10^(f+1) * 10^q := by
  rw [← Nat.pow_add,← Nat.pow_add,Nat.add_assoc f 1,Nat.add_comm 1,← Nat.add_assoc]
  exact size

theorem round_size (size : atOrder x (f+q)) :
    atOrder (carry (round x (10^q)) q f).coefficient f := by
  obtain ⟨lo,hi⟩ := scaled_order size
  obtain ⟨low,high⟩ := round_bounds x (10^q)
  exact carry_size (Nat.le_trans ((Nat.le_div_iff_mul_le (ten_pos q)).mpr lo) low)
    (Nat.le_trans high ((Nat.div_lt_iff_lt_mul (ten_pos q)).mpr hi)) _

theorem Closest.scale (chosen : Closest x (10^q) n) (s : Nat) :
    Closest (x*10^s) (10^(q+s)) n := by
  intro j
  rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact (chosen j).scale (ten_pos s)

theorem Closest.allPowers (chosen : Closest x (10^q) n)
    (lo : 10^f * 10^q ≤ x) (size : atOrder c f) (p : Nat) :
    Prefer x (n*10^q) (c*10^p) := by
  rcases Nat.lt_or_ge p q with small|large
  · apply (chosen (10^f)).below _ lo
    have shift := Nat.pow_le_pow_right (by decide : 0 < 10) (show p+1 ≤ q from small)
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right size.2 (ten_pos p))
    rw [← Nat.pow_add,Nat.add_assoc,Nat.add_comm 1,Nat.pow_add]
    exact Nat.mul_le_mul_left _ shift
  · have test := chosen (c*10^(p-q))
    rw [Nat.mul_assoc c,← Nat.pow_add,Nat.sub_add_cancel large] at test
    exact test

theorem grid_optimal (size : atOrder x (f+q)) :
    Significant x f (carry (round x (10^q)) q f) := by
  refine ⟨round_size size,?_⟩
  intro c p s digits
  rw [carry_amount,Nat.mul_assoc,← Nat.pow_add]
  have lo := Nat.mul_le_mul_right (10^s) (scaled_order size).1
  rw [Nat.mul_assoc,← Nat.pow_add] at lo
  exact ((rounded x (ten_pos q)).scale s).allPowers lo digits p

theorem min_order (pos : 0 < m) : 100 ≤ order (exactValue m) := by
  have lower : factor ≤ exactValue m := by
    have nonzero := exact_positive pos
    unfold exactValue Decimal.point at nonzero ⊢
    have ge : 1 ≤ units m := Nat.pos_of_ne_zero (by
      intro eq
      rw [eq,Nat.zero_mul] at nonzero
      exact Nat.lt_irrefl _ nonzero)
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ ge)
  apply Nat.le_of_not_gt
  intro small
  have lt := (order_valid (exact_positive pos)).2
  have le := Nat.pow_le_pow_right (by decide : 0 < 10)
    (show order (exactValue m)+1 ≤ 100 from small)
  exact Nat.not_lt_of_le lower (Nat.lt_of_lt_of_le lt
    (Nat.le_trans le (by decide +kernel : 10^100 ≤ factor)))

theorem significant_nearest (pos : 0 < m) (limit : f ≤ 100) :
    Significant (exactValue m) f (significant m f) := by
  apply grid_optimal
  rw [Nat.add_sub_of_le (Nat.le_trans limit (min_order pos))]
  exact order_valid (exact_positive pos)

theorem Significant.unique (left : Significant x f r) (right : Significant x f u) :
    r.amount = u.amount := by
  have a := left.2 u.coefficient u.power 0 right.1
  have b := right.2 r.coefficient r.power 0 left.1
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one] at a b
  exact a.unique b
end JsProof.Test262.NumberFormat

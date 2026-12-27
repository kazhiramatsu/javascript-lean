import Test262NumberFormatGrid

/-!
Shortest decimal conversions may admit several final digits. Our source
profile certifies uniqueness before comparing a spelling. It compares
both adjacent coefficients at the chosen grid and also the largest
coefficient from the next smaller decade. A failed guard has no verdict.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
open Decimal

def ceilingBelow (f q : Nat) := (10^(f+1)-1) * 10^(q-1)

def Isolated (m f : Nat) (r : Pair) : Prop :=
  0 < r.power ∧ rank (ceilingBelow f r.power) factor < m ∧
    rank ((r.coefficient-1)*10^r.power) factor < m ∧
    m < rank ((r.coefficient+1)*10^r.power) factor

instance (m f : Nat) (r : Pair) : Decidable (Isolated m f r) := by
  unfold Isolated
  infer_instance

def Unique (m : Nat) (r : Pair) : Prop :=
  ShortestDecimal m r ∧
  ∀ c e, atOrder c (order r.coefficient) → ReadsAs m c e →
    c = r.coefficient ∧ e = r.exponent

variable {m f c p a j : Nat} {r : Pair}

theorem lower_grid (digits : atOrder c f) (lt : p < r.power) :
    c*10^p ≤ ceilingBelow f r.power :=
  Nat.mul_le_mul (Nat.le_pred_of_lt digits.2)
    (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt lt))

theorem higher_grid (sz : atOrder r.coefficient f) (digits : atOrder c f) (gt : r.power < p) :
    (r.coefficient+1)*10^r.power ≤ c*10^p := by
  have up := Nat.mul_le_mul digits.1 (Nat.pow_le_pow_right (by decide : 0 < 10) gt)
  refine Nat.le_trans (Nat.mul_le_mul_right (10^r.power) sz.2) ?_
  rw [← Nat.pow_add,Nat.add_assoc,Nat.add_comm 1,Nat.pow_add]
  exact up

theorem Isolated.power (guarded : Isolated m f r) (sz : atOrder r.coefficient f)
    (digits : atOrder c f) (ok : Accepts m (10^p) c) : p = r.power := by
  have eq := (nearest_iff _ factor_positive _).mp ok
  rcases Nat.lt_trichotomy p r.power with less|same|more
  · have le := rank_monotone factor_positive (lower_grid digits less)
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq eq.symm) le) guarded.2.1)
  · exact same
  · have le := rank_monotone factor_positive (higher_grid sz digits more)
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans le (Nat.le_of_eq eq)) guarded.2.2.2)

theorem Isolated.coefficient (guarded : Isolated m f r) (ok : Accepts m (10^r.power) c) :
    c = r.coefficient := by
  have eq := (nearest_iff _ factor_positive _).mp ok
  rcases Nat.lt_trichotomy c r.coefficient with less|same|more
  · have le := rank_monotone factor_positive (Nat.mul_le_mul_right (10^r.power) (Nat.le_pred_of_lt less))
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq eq.symm) le) guarded.2.2.1)
  · exact same
  · have le := rank_monotone factor_positive (Nat.mul_le_mul_right (10^r.power) more)
    exact False.elim (Nat.not_lt_of_le (Nat.le_trans le (Nat.le_of_eq eq)) guarded.2.2.2)

theorem Isolated.notTiny (guarded : Isolated m f r) (digits : atOrder c f)
    (large : 1074 < j+1) (ok : ReadsAs m c (.negSucc j)) : False := by
  have tooLow := guarded.2.1
  have less : ceilingBelow f r.power < exactValue m := by
    apply Nat.lt_of_not_ge
    intro le
    have mono := rank_monotone factor_positive le
    exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq (rank_exact factor_positive ok.1).symm)
      mono) tooLow
  have lower : c * scale * factor ≤ ceilingBelow f r.power * 10^(j+1) := by
    have weak := lower_grid digits guarded.1
    rw [Nat.pow_zero,Nat.mul_one] at weak
    rw [Nat.mul_assoc,subnormal_scaling]
    exact Nat.mul_le_mul weak (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt large))
  have impossible := inside (n := c * scale) ok (ten_pos _) lower (Nat.le_of_lt less)
  exact Nat.ne_of_lt tooLow ((nearest_iff _ factor_positive _).mp impossible)

theorem Isolated.rival (guarded : Isolated m f r) (sz : atOrder r.coefficient f)
    (digits : atOrder c f) {e : Int} (ok : ReadsAs m c e) :
    c = r.coefficient ∧ e = r.exponent := by
  cases e with
  | ofNat j =>
    have a := positive_exponent.mp ok
    have pow := guarded.power sz digits a
    rw [pow] at a
    refine ⟨guarded.coefficient a,?_⟩
    have ge : 1074 ≤ j+1074 := Nat.le_add_left _ _
    rw [Pair.exponent,← pow,ite_eq_left ge,Nat.add_sub_cancel]
  | negSucc j =>
    rcases Nat.lt_or_ge 1074 (j+1) with large | small
    · exact False.elim (guarded.notTiny digits large ok)
    have a := (negative_exponent small).mp ok
    have pow := guarded.power sz digits a
    rw [pow] at a
    refine ⟨guarded.coefficient a,?_⟩
    have eq : 1074-(j+1) = 1073-j := Nat.succ_sub_succ_eq_sub _ _
    have lt : 1073-j < 1074 := Nat.lt_succ_of_le (Nat.sub_le _ _)
    rw [Pair.exponent,← pow,eq,ite_eq_right (Nat.not_le_of_lt lt),
      Nat.sub_sub_self (Nat.le_of_succ_le_succ small)]

theorem unique_shortest (pos : 0 < m) (bound : m < infinity)
    (guarded : Isolated m (order (shortest m).coefficient) (shortest m)) :
    Unique m (shortest m) := by
  have shortest_ok := shortest_decimal pos bound
  exact ⟨shortest_ok,fun _ _ digits ok => guarded.rival (order_valid shortest_ok.1) digits ok⟩

def shortest? (m : Nat) : Option Pair :=
  let r := shortest m
  if Isolated m (order r.coefficient) r then some r else none

theorem shortest_unique (pos : 0 < m) (bound : m < infinity) (ok : shortest? m = some r) :
    Unique m r := by
  unfold shortest? at ok
  dsimp only at ok
  split at ok
  next check => cases ok; exact unique_shortest pos bound check
  cases ok
end JsProof.Test262.NumberFormat

import Test262NumberTextMinimal

/-! Compare decimal significands at arbitrary integer exponents, even
when a proposed decimal needs more than 1,074 fractional digits. A
single rescaling relates the integer search to the binary64 rounding
relation for a rational number. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

variable {m n d a c j b p q : Nat} {r : Pair}

def ReadsAs (m c : Nat) (e : Int) : Prop :=
  Nearest ((parts c e).1 * scale) (parts c e).2 m

theorem subnormal_scaling : scale * factor = 10^1074 := by
  rw [scale,factor,← Nat.mul_pow]

theorem equivalent_units (pos : 0 < d) (same : n * 10^1074 = c * 10^q * d) :
    Nearest (n * scale) d m ↔ Accepts m (10^q) c := by
  have cross : n * scale * factor = c * 10^q * d := by
    rw [Nat.mul_assoc,subnormal_scaling,same]
  exact ⟨fun h => h.scale_congr pos factor_positive cross,
    fun h => Nearest.scale_congr h factor_positive pos cross.symm⟩

theorem positive_exponent : ReadsAs m c (.ofNat j) ↔ Accepts m (10^(j+1074)) c := by
  unfold ReadsAs
  simp only [parts]
  apply equivalent_units Nat.zero_lt_one
  rw [Nat.pow_add,Nat.mul_one,Nat.mul_assoc]

theorem negative_exponent (small : j+1 ≤ 1074) :
    ReadsAs m c (.negSucc j) ↔ Accepts m (10^(1074-(j+1))) c := by
  unfold ReadsAs
  simp only [parts]
  apply equivalent_units (ten_pos _)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel small]

def Pair.exponent (r : Pair) : Int :=
  if 1074 ≤ r.power then .ofNat (r.power-1074) else .negSucc (1073-r.power)

theorem exponent_correct (r : Pair) :
    ReadsAs m r.coefficient r.exponent ↔ Accepts m (10^r.power) r.coefficient := by
  rw [Pair.exponent]
  split
  next high => rw [positive_exponent,Nat.sub_add_cancel high]
  next low =>
    have le : r.power ≤ 1073 := Nat.le_of_lt_succ (Nat.lt_of_not_ge low)
    have same : 1073-r.power+1 = 1074-r.power := (Nat.succ_sub le).symm
    have bound : 1073-r.power+1 ≤ 1074 := by rw [same]; exact Nat.sub_le _ _
    rw [negative_exponent bound,same,Nat.sub_sub_self (Nat.le_succ_of_le le)]

theorem ReadsAs.positive {e : Int} (h : ReadsAs m c e) (pos : 0 < m) : 0 < c := by
  apply Nat.pos_of_ne_zero
  intro zero
  have small : Nearest (0 * scale) 1 m := by
    apply Nearest.equivalent h (parts_positive _ _) Nat.zero_lt_one
    rw [zero,Nat.zero_mul]
    cases e <;> simp only [parts,Nat.zero_mul]
  have atZero : 0 * scale = point 1 0 := by
    rw [point,subnormal_interval (Nat.zero_le _),Nat.zero_mul,Nat.zero_mul]
  have eq := (nearest_iff _ Nat.zero_lt_one _).mp small
  rw [atZero,rank_exact Nat.zero_lt_one (Nat.zero_le _)] at eq
  exact Nat.ne_of_gt pos eq.symm

theorem inside (h : Nearest n d m) (hd : 0 < d)
    (lo : n * factor ≤ a * d) (hi : a ≤ exactValue m) :
    Nearest a factor m := by
  have positive := Nat.mul_pos hd factor_positive
  have left : Nearest (n * factor) (d * factor) m := h.scale_congr hd positive
    (by rw [Nat.mul_assoc,Nat.mul_comm d])
  have right : Nearest (exactValue m*d) (d * factor) m := by
    have center : Nearest (exactValue m) factor m :=
      (nearest_iff _ factor_positive _).mpr (rank_exact factor_positive h.1)
    exact center.scale_congr factor_positive positive (Nat.mul_assoc _ _ _).symm
  have lower := (nearest_iff _ positive _).mp left
  have upper := (nearest_iff _ positive _).mp right
  have mid : Nearest (a*d) (d*factor) m := (nearest_iff _ positive _).mpr
    (Nat.le_antisymm
      (Nat.le_trans (rank_monotone positive (Nat.mul_le_mul_right d hi)) (Nat.le_of_eq upper))
      (Nat.le_trans (Nat.le_of_eq lower.symm) (rank_monotone positive lo)))
  exact mid.scale_congr positive factor_positive (Nat.mul_assoc _ _ _)

theorem Selected.significand_minimum (s : Selected m b r) (size : atOrder (exactValue m) b)
    (pos : 0 < m) {e : Int} (h : ReadsAs m c e) : 10^(b-r.power) ≤ c := by
  cases e with
  | ofNat j => exact s.minimum size pos (positive_exponent.mp h)
  | negSucc j =>
    rcases Nat.lt_or_ge 1074 (j+1) with large|small
    · rcases Nat.eq_or_lt_of_le s.1 with eq|strict
      · rw [eq,Nat.sub_self,Nat.pow_zero]
        exact h.positive pos
      have lower : 10^b ≤ c := by
        apply Nat.le_of_not_gt
        intro tiny
        have le : c * scale * factor ≤ 10^b * 10^(j+1) := by
          rw [Nat.mul_assoc,subnormal_scaling]
          exact Nat.mul_le_mul (Nat.le_of_lt tiny)
            (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt large))
        have middle := inside (n := c * scale) h (ten_pos (j+1)) le size.1
        apply s.no_multiple strict strict 1
        unfold Accepts
        rw [Nat.one_mul]
        exact middle
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le _ _)) lower
    · exact s.minimum size pos ((negative_exponent small).mp h)

def ShortestDecimal (m : Nat) (r : Pair) : Prop :=
  0 < r.coefficient ∧ ReadsAs m r.coefficient r.exponent ∧
  ∀ c e k, ReadsAs m c e → c < 10^k → r.coefficient < 10^k

theorem Selected.shortest_decimal (s : Selected m b r) (size : atOrder (exactValue m) b)
    (pos : 0 < m) : ShortestDecimal m r.normalize := by
  refine ⟨s.accepted.positive pos,(exponent_correct _).mpr s.accepted,?_⟩
  intro c e k ok small
  have gt : b-r.power < k := Nat.lt_of_not_ge fun le =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) le)
      (s.significand_minimum size pos ok)) small
  exact Nat.lt_of_lt_of_le (s.normal_upper size) (Nat.pow_le_pow_right (by decide) gt)

theorem shortest_decimal (pos : 0 < m) (bound : m < infinity) :
    ShortestDecimal m (shortest m) :=
  (search_selected (Nat.le_of_lt bound) _).shortest_decimal (order_valid (exact_positive pos)) pos

end JsProof.Test262.NumberText

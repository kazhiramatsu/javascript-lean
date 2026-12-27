import Test262NumberTextSearch

/-! Every admissible decimal on the lattice needs at least as many
digits as the chosen one. A carry from 9 to 10 is encoded as 1 at
the next power. The argument compares all powers, not just the pairs
of adjacent values tested during search. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

variable {m d c a p q b : Nat} {r : Pair}

theorem accepts_lower_power (h : Accepts m (10^q) c)
    (le : c * 10^q ≤ 10^b) (hi : 10^b ≤ exactValue m) : Accepts m (10^b) 1 := by
  have first := (nearest_iff _ factor_positive _).mp h
  have last : rank (exactValue m) factor = m := rank_exact factor_positive h.1
  unfold Accepts
  rw [Nat.one_mul]
  apply (nearest_iff _ factor_positive _).mpr
  exact Nat.le_antisymm (Nat.le_trans (rank_monotone factor_positive hi) (Nat.le_of_eq last))
    (Nat.le_trans (Nat.le_of_eq first.symm) (rank_monotone factor_positive le))

theorem Accepts.positive (pos : 0 < m) (h : Accepts m d c) : 0 < c := by
  apply Nat.pos_of_ne_zero
  intro eq
  have first := (nearest_iff _ factor_positive _).mp h
  have start : point factor 0 = 0 := by
    rw [point,subnormal_interval (Nat.zero_le _),Nat.zero_mul]
  rw [eq,Nat.zero_mul,← start,rank_exact factor_positive (Nat.zero_le _)] at first
  exact Nat.ne_of_gt pos first.symm

theorem Selected.no_smaller (s : Selected m b r) (size : atOrder (exactValue m) b)
    (strict : r.power < b) (h : Accepts m (10^q) c) : 10^b < c*10^q :=
  Nat.lt_of_not_ge fun le =>
    s.no_multiple strict strict _ (accepts_lower_power h le size.1)

theorem Selected.minimum (s : Selected m b r) (size : atOrder (exactValue m) b)
    (pos : 0 < m) (h : Accepts m (10^q) c) : 10^(b-r.power) ≤ c := by
  rcases Nat.eq_or_lt_of_le s.1 with eq|strict
  · rw [eq,Nat.sub_self,Nat.pow_zero]
    exact h.positive pos
  have sub : q ≤ r.power := Nat.le_of_not_gt fun gt => s.no_multiple strict gt _ h
  apply Nat.le_of_not_gt
  intro small
  have lower := s.no_smaller size strict h
  have up := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide : 0 < 10) sub))
    (Nat.mul_lt_mul_of_pos_right small (ten_pos r.power))
  rw [← Nat.pow_add,Nat.sub_add_cancel s.1] at up
  exact Nat.lt_asymm lower up

theorem Selected.normal_upper (s : Selected m b r) (size : atOrder (exactValue m) b) :
    r.normalize.coefficient < 10^(b-r.power+1) := by
  rw [Pair.normalize]
  split
  · exact Nat.lt_of_lt_of_le (by decide : 1 < 10^1)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.succ_pos _))
  next ne =>
    exact Nat.lt_of_le_of_ne (s.upper size) fun eq => ne (s.carry eq).2

theorem Selected.normal_lower (s : Selected m b r) (size : atOrder (exactValue m) b) :
    10^(b-r.power) ≤ r.normalize.coefficient := by
  rw [Pair.normalize]
  split
  next ten =>
    have same : r.power = b := Nat.le_antisymm s.1 (Nat.le_of_not_gt fun h =>
      s.indivisible h (by rw [ten]; exact Nat.dvd_refl _))
    rw [same,Nat.sub_self]
    exact Nat.le_refl _
  · exact s.lower size

def Pair.amount (r : Pair) := r.coefficient * 10^r.power

theorem Pair.normalize_amount (r : Pair) : r.normalize.amount = r.amount := by
  rw [Pair.normalize]
  split
  next eq =>
    change 1*10^(r.power+1) = r.coefficient*10^r.power
    rw [Nat.one_mul,Nat.pow_succ,eq,Nat.mul_comm]
  · rfl

theorem Selected.accepted (s : Selected m b r) :
    Accepts m (10^r.normalize.power) r.normalize.coefficient := by
  change Nearest r.normalize.amount factor m
  rw [Pair.normalize_amount]
  exact s.2.1.1

def Minimal (m : Nat) (r : Pair) : Prop :=
  0 < r.coefficient ∧ Accepts m (10^r.power) r.coefficient ∧
  ∀ c q k, Accepts m (10^q) c → c < 10^k → r.coefficient < 10^k

theorem Selected.minimal (s : Selected m b r) (size : atOrder (exactValue m) b)
    (pos : 0 < m) : Minimal m r.normalize := by
  refine ⟨s.accepted.positive pos,s.accepted,?_⟩
  intro c q k ok small
  have gt : b-r.power < k := Nat.lt_of_not_ge fun le =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) le)
      (s.minimum size pos ok)) small
  exact Nat.lt_of_lt_of_le (s.normal_upper size) (Nat.pow_le_pow_right (by decide) gt)

theorem shortest_minimal (pos : 0 < m) (bound : m ≤ infinity) :
    Minimal m (shortest m) :=
  (search_selected bound _).minimal (order_valid (exact_positive pos)) pos

end JsProof.Test262.NumberText

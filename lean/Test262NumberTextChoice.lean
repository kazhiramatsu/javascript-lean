import Test262NumberTextInterval

/-! Each successful grid selection is best among all coefficients
that round to the requested binary64 value. The unrestricted nearest
integer may fail on the narrower side of a power-of-two boundary. In
that case the other neighbor is still considered. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberText
open Values

open Values.Binary64 Decimal

variable {m d c : Nat}

theorem prefer_left (pos : 0 < d) (ok : Accepts m d (exactValue m/d))
    (no : ¬Accepts m d (exactValue m/d+1)) : Best m d (exactValue m/d) := by
  refine ⟨ok,?_⟩
  intro j hj
  rcases Nat.lt_trichotomy j (exactValue m/d) with lower|eq|gt
  · have mul := Nat.mul_lt_mul_of_pos_right lower pos
    have le := Nat.div_mul_le_self (exactValue m) d
    have lt := Nat.lt_of_lt_of_le mul le
    right; left
    rw [dist_left le,dist_left (Nat.le_of_lt lt)]
    exact Nat.sub_lt_sub_left lt mul
  · exact .inl eq.symm
  · exact False.elim (no (from_above hj pos gt))

theorem prefer_right (pos : 0 < d) (no : ¬Accepts m d (exactValue m/d))
    (ok : Accepts m d (exactValue m/d+1)) : Best m d (exactValue m/d+1) := by
  refine ⟨ok,?_⟩
  intro j hj
  rcases Nat.lt_or_ge (exactValue m/d) j with hi|lo
  case inr => exact False.elim (no (from_below hj lo))
  rcases Nat.eq_or_lt_of_le hi with eq|gt
  · exact .inl eq
  have mul := Nat.mul_lt_mul_of_pos_right gt pos
  have le := Nat.le_of_lt (upper (exactValue m) pos)
  right; left
  rw [dist_right le,dist_right (Nat.le_trans le (Nat.le_of_lt mul))]
  exact Nat.sub_lt_sub_right le mul

def Choice (m d : Nat) : Option Nat → Prop
  | none => ∀ j, ¬Accepts m d j
  | some i => Best m d i ∧ (i = exactValue m / d ∨ i = exactValue m / d + 1)

theorem choose_correct (m : Nat) (pos : 0 < d) : Choice m d (choose m d) := by
  rw [choose]
  dsimp only
  split
  next lower =>
    have left := fits_iff.mp lower
    split
    next upper =>
      have right := fits_iff.mp upper
      have cases : roundEven (exactValue m) d = exactValue m/d ∨
          roundEven (exactValue m) d = exactValue m/d+1 := by
        rw [roundEven]
        dsimp only
        split
        · exact .inl rfl
        · exact .inr rfl
      refine ⟨⟨?_,fun k _ => nearest_even _ d pos k⟩,cases⟩
      rcases cases with h|h
      · rw [h]; exact left
      · rw [h]; exact right
    next missing =>
      exact ⟨prefer_left pos left (fun h => missing (fits_iff.mpr h)),.inl rfl⟩
  next missing =>
    have no : ¬Accepts m d (exactValue m/d) := fun h => missing (fits_iff.mpr h)
    split
    next upper => exact ⟨prefer_right pos no (fits_iff.mp upper),.inr rfl⟩
    next other =>
      intro j hj
      rcases Nat.lt_or_ge (exactValue m/d) j with hi|lo
      · exact other (fits_iff.mpr (from_above hj pos hi))
      · exact no (from_below hj lo)

theorem choose_none (pos : 0 < d) : choose m d = none ↔ ∀ j, ¬Accepts m d j := by
  have h := choose_correct m pos
  cases eq : choose m d with
  | none => rw [eq] at h; exact ⟨fun _ => h,fun _ => rfl⟩
  | some j =>
    rw [eq] at h
    constructor
    · intro contra; cases contra
    · intro miss; exact False.elim (miss j h.1.1)

theorem chosen (pos : 0 < d) (h : choose m d = some c) :
    Best m d c ∧ (c = exactValue m / d ∨ c = exactValue m / d + 1) := by
  have result := choose_correct m pos
  rw [h] at result
  exact result

theorem unit_grid (bound : m ≤ infinity) : Best m 1 (exactValue m) := by
  refine ⟨?_,?_⟩
  · apply (nearest_iff _ factor_positive _).mpr
    rw [Nat.mul_one]
    exact rank_exact factor_positive bound
  · intro j _
    have h := nearest_even (exactValue m) 1 (Nat.zero_lt_one) j
    have eq := round_exact (Nat.zero_lt_one) (Nat.one_dvd (exactValue m))
    rw [Nat.mul_one] at eq
    rw [eq] at h
    exact h

end JsProof.Test262.NumberText

import ObjectArraySearchWindow

/-!
ECMA-262 (2025) §6.1.6.1.20. In any radix between 2 and 36 an
exact, positive integer smaller than the base admits n = k = 1.
That is already the smallest possible digit count. Use the Number
representation to check this domain and decline all larger magnitudes.
-/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix
open Values
open Objects.ArraySearch (truncate trunc_nat trunc_negative)

def Valid (r : Nat) := 2 ≤ r ∧ r ≤ 36

def code (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

def decode (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c < 58 then some (c - 48)
  else if 97 ≤ c ∧ c < 123 then some (c - 87)
  else none

theorem decode_code {d : Nat} (small : d < 36) : decode (code d) = some d := by
  rw [code]
  split
  next h =>
    have lim : 48 + d < 58 := Nat.add_lt_add_left h 48
    rw [decode,ite_eq_left ⟨Nat.le_add_right _ _,lim⟩,Nat.add_sub_cancel_left]
  next h =>
    have lo : 97 ≤ 87 + d := Nat.add_le_add_left (Nat.le_of_not_gt h) 87
    have hi : 87 + d < 123 := Nat.add_lt_add_left small 87
    have bad : ¬ (48 ≤ 87+d ∧ 87+d < 58) := fun k =>
      (Nat.not_lt_of_le (Nat.le_trans (by decide : 58 ≤ 97) lo)) k.2
    rw [decode,ite_eq_right bad,ite_eq_left ⟨lo,hi⟩,Nat.add_sub_cancel_left]

theorem injective {d e : Nat} (a : d < 36) (b : e < 36) (eq : code d = code e) : d = e :=
  Option.some.inj ((decode_code a).symm.trans ((congrArg decode eq).trans (decode_code b)))

structure OneDigit (r d : Nat) : Prop where
  positive : 1 ≤ d
  below : d < r
  exactValue : (Number.ofNat d).finiteUnits = some (false,d*2^1074)
  readback : decode (code d) = some d

theorem one_digit (base : Valid r) (pos : 0 < d) (fits : d < r) : OneDigit r d := by
  have small := Nat.lt_of_lt_of_le fits base.2
  exact ⟨pos,fits,Number.natural_exact (Nat.le_trans (Nat.le_of_lt small) (by decide)),
    decode_code small⟩

-- The significant integer s is d itself, with radix exponent n-k = 0.
-- This witness fixes the positive value exactly. Even permitting other
-- binary64 rounding witnesses cannot reduce its length below one.
theorem OneDigit.significand (h : OneDigit r d) :
    r^(1-1) ≤ d ∧ d < r^1 ∧
      (Number.ofNat d).finiteUnits = some (false,d*r^(1-1)*2^1074) ∧
      decode (code d) = some d := by
  rw [Nat.pow_one,show (1:Nat)-1 = 0 from rfl,Nat.pow_zero,Nat.mul_one]
  exact ⟨h.positive,h.below,h.exactValue,h.readback⟩

def infinity : Text := [73,110,102,105,110,105,116,121]

def render (r : Nat) (n : Number) : Option Text :=
  if n = .nan then some [78,97,78]
  else if n = .posInfinity then some infinity
  else if n = .negInfinity then some (45 :: infinity)
  else if n.isZero then some [48]
  else match truncate n with
    | .natural d =>
      if 0 < d ∧ d < r ∧ n = Number.ofNat d then some [code d] else none
    | .negative k =>
      if k+1 < r ∧ n = (Number.ofNat (k+1)).negate then some [45,code (k+1)] else none
    | _ => none

inductive Spells (r : Nat) : Number → Text → Prop where
  | nan : Spells r .nan [78,97,78]
  | plus : Spells r .posInfinity infinity
  | minus : Spells r .negInfinity (45 :: infinity)
  | zero (eq : n = .posZero ∨ n = .negZero) : Spells r n [48]
  | digit (single : OneDigit r d) : Spells r (.ofNat d) [code d]
  | negative (single : OneDigit r d) : Spells r (Number.ofNat d).negate [45,code d]

theorem spelled (base : Valid r) (ok : render r n = some t) : Spells r n t := by
  unfold render at ok
  split at ok
  next h => cases h; cases ok; exact .nan
  split at ok
  next h => cases h; cases ok; exact .plus
  split at ok
  next h => cases h; cases ok; exact .minus
  split at ok
  next h => cases ok; exact .zero ((Number.isZero_iff _).mp h)
  cases part : truncate n <;> rw [part] at ok
  · cases ok
  · dsimp only at ok
    split at ok
    next h =>
      cases ok
      rw [h.2]
      exact .negative (one_digit base (Nat.succ_pos _) h.1)
    · cases ok
  · dsimp only at ok
    split at ok
    next h =>
      cases ok
      rw [h.2.2]
      exact .digit (one_digit base h.1 h.2.1)
    · cases ok
  · cases ok

private theorem finite_nonzero (hit : truncate n = offset)
    (nz : offset ≠ .natural 0) (pos : offset ≠ .posInfinity) (neg : offset ≠ .negInfinity) :
    n ≠ .nan ∧ n ≠ .posInfinity ∧ n ≠ .negInfinity ∧ n.isZero = false := by
  refine ⟨fun h => nz (by cases h;exact hit.symm),fun h => pos (by cases h;exact hit.symm),
    fun h => neg (by cases h;exact hit.symm),Bool.eq_false_iff.mpr ?_⟩
  intro h
  cases (Number.isZero_iff _).mp h with
  | inl eq => cases eq; exact nz hit.symm
  | inr eq => cases eq; exact nz hit.symm

theorem render_iff (base : Valid r) : render r n = some t ↔ Spells r n t := by
  refine ⟨spelled base,?_⟩
  intro spec
  cases spec with
  | nan | plus | minus => rfl
  | zero eq => cases eq <;> subst n <;> rfl
  | @digit d single =>
    have small := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le single.below base.2))
      (by decide : 36 ≤ 2^53)
    have hit := trunc_nat small
    obtain ⟨nan,plus,minus,z⟩ := finite_nonzero hit
      (fun h => Nat.ne_of_gt single.positive (Objects.ArraySearch.Offset.natural.inj h))
      (by intro h;cases h) (by intro h;cases h)
    rw [render,ite_eq_right nan,ite_eq_right plus,ite_eq_right minus,z,hit]
    exact ite_eq_left (show 0 < d ∧ d < r ∧ Number.ofNat d = Number.ofNat d from
      ⟨single.positive,single.below,rfl⟩)
  | @negative d single =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero 0 single.positive)
    | succ d =>
      have small := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le single.below base.2))
        (by decide : 36 ≤ 2^53)
      have hit := trunc_negative small
      rw [Number.ofInt_negSucc] at hit
      obtain ⟨nan,plus,minus,z⟩ := finite_nonzero hit
        (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
      rw [render,ite_eq_right nan,ite_eq_right plus,ite_eq_right minus,z,hit]
      exact ite_eq_left (show d+1 < r ∧ (Number.ofNat (d+1)).negate =
        (Number.ofNat (d+1)).negate from ⟨single.below,rfl⟩)

end JsProof.Test262.NumberRadix

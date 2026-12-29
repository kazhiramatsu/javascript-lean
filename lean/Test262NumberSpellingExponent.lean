import Test262NumericTextRules

/-!
For any integer exponent and any coefficient of at most twenty decimal digits, compute the exact binary64 rounding. Large positive exponents are beyond the virtual endpoint. Large negative exponents lie strictly below half the first subnormal. Neither branch constructs the giant power at run time.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSpelling
open JsProof.Values
open JsProof.Values.Binary64 (infinity units)
open Decimal (scale point Rounded rank parts)

def exceptional (sign : Bool) : Number := if sign then .negInfinity else .posInfinity

theorem reaches (c e : Nat) (nonzero : 0 < c) (large : 309 ≤ e) :
    point 1 infinity ≤ c * 10^e * scale := by
  rw [point,Nat.mul_one,Decimal.virtual_endpoint]
  have at309 : 2^1024 ≤ 10^309 := by decide
  exact Nat.mul_le_mul_right scale (Nat.le_trans at309
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) large) (Nat.le_mul_of_pos_left _ nonzero)))

theorem overflow (sign : Bool) (c e : Nat) (nonzero : 0 < c) (large : 309 ≤ e) :
    Rounded sign (c * 10^e) 1 (exceptional sign) := by
  refine ⟨Nat.zero_lt_one,infinity,?_,?_⟩
  · exact (Decimal.nearest_iff _ Nat.zero_lt_one _).mpr
      (ite_eq_left (reaches c e nonzero large))
  · cases sign <;> rfl

theorem sub_point (d : Nat) : point d 0 = 0 ∧ point d 1 = d := by
  exact ⟨Nat.zero_mul d,Nat.one_mul d⟩

theorem nearest_zero (t d : Nat) (small : t+t < d) : Decimal.Nearest t d 0 := by
  have bound := Nat.lt_of_le_of_lt (Nat.le_add_right t t) small
  have positive := Nat.lt_of_le_of_lt (Nat.zero_le _) bound
  have lo : point d 0 ≤ t := by rw [(sub_point _).1];exact Nat.zero_le _
  have hi : t < point d (0+1) := by rw [(sub_point _).2];exact bound
  have best := Decimal.select_nearest positive (by decide) lo hi
  have pick : Decimal.select t d 0 = 0 := by
    rw [Decimal.select,(sub_point d).1,(sub_point d).2,Nat.sub_zero]
    exact ite_eq_left (.inl (Nat.lt_sub_of_add_lt small))
  rw [pick] at best
  exact best

theorem underflow (sign : Bool) (c e : Nat) (bounded : c < 10^20) (large : 345 ≤ e) :
    Rounded sign c (10^e) (.signed sign 0) := by
  have factor : c * scale ≤ 10^20 * scale := Nat.mul_le_mul_right scale (Nat.le_of_lt bounded)
  have bound : 10^20 * scale + 10^20 * scale < 10^345 := by decide
  have small := Nat.lt_of_le_of_lt (Nat.add_le_add factor factor)
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) large))
  exact ⟨Nat.pow_pos (by decide),0,nearest_zero _ _ small,rfl⟩

def direct (sign : Bool) (c : Nat) (e : Int) :=
  let p := parts c e
  Number.fromMagnitude sign (rank (p.1 * scale) p.2)

def round (sign : Bool) (c : Nat) : Int → Number
  | .ofNat e =>
    if c = 0 then .signed sign 0 else
    if 309 ≤ e then exceptional sign else direct sign c (.ofNat e)
  | .negSucc k => if 345 ≤ k+1 then .signed sign 0 else direct sign c (.negSucc k)

theorem direct_rounded (sign : Bool) (c : Nat) (e : Int) :
    Rounded sign (parts c e).1 (parts c e).2 (direct sign c e) :=
  ⟨Decimal.parts_positive c e,_,Decimal.rank_nearest _ (Decimal.parts_positive c e),rfl⟩

theorem round_correct (sign : Bool) {c : Nat} (bounded : c < 10^20) (e : Int) :
    Rounded sign (parts c e).1 (parts c e).2 (round sign c e) := by
  cases e with
  | ofNat e =>
    rw [round]
    split
    · rename_i z
      rw [parts,z,Nat.zero_mul]
      exact (Decimal.ofRatio_iff _ _ _ _).mp (Decimal.ofRatio_zero sign Nat.zero_lt_one)
    · rename_i nz
      split
      · rename_i big
        exact overflow _ _ _ (Nat.pos_of_ne_zero nz) big
      · exact direct_rounded _ _ _
  | negSucc k =>
    rw [round]
    split
    · rename_i big
      exact underflow _ _ _ bounded big
    · exact direct_rounded _ _ _

def fromParts (sign : Bool) (c : Nat) (e : Int) : Option Number :=
  if c < 10^20 then some (round sign c e) else none

theorem fromParts_iff :
    fromParts sign c e = some x ↔ c < 10^20 ∧ Rounded sign (parts c e).1 (parts c e).2 x := by
  constructor
  · intro yes
    unfold fromParts at yes
    split at yes
    · rename_i small
      cases yes
      exact ⟨small,round_correct _ small _⟩
    · cases yes
  · rintro ⟨small,ok⟩
    rw [fromParts,ite_eq_left small]
    exact congrArg some ((round_correct sign small e).unique ok)

theorem extends_old (old : Decimal.ofParts sign c e = some x) :
    fromParts sign c e = some x := by
  obtain ⟨bounded,_,h⟩ := (Decimal.ofParts_iff _ _ _ _).mp old
  exact fromParts_iff.mpr ⟨bounded,h⟩

end JsProof.Test262.NumberSpelling

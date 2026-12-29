import Test262ObjectBoxNumbers
import Test262DecimalEquiv
import Test262AnnexPropertyHeap
import Test262Reflexivity

/-!
Binary64 represented in units of the smallest positive subnormal. Every power of two from 2^(-1074) through 2^1023 has an exact encoding, including the normal/subnormal transition. Linking finite multiplication to the global nearest-even specification also covers signed operands and overflow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

def magnitude (k : Nat) :=
  if k ≤ 52 then 2^k else (k-52) * unit + unit

def ulpPower (k : Nat) := Number.fromMagnitude false (magnitude k)

theorem magnitude_valid (bound : k ≤ 2097) :
    magnitude k < infinity ∧ units (magnitude k) = 2^k := by
  rw [magnitude]
  split
  next low =>
    have le : 2^k ≤ unit := Nat.pow_le_pow_right (by decide) low
    exact ⟨Nat.lt_of_le_of_lt le (by decide),Decimal.subnormal_interval le⟩
  next high =>
    have le : k-52 ≤ 2045 := Nat.sub_le_sub_right bound 52
    have limit := Nat.add_le_add_right (Nat.mul_le_mul_right unit le) unit
    refine ⟨Nat.lt_of_le_of_lt limit (by decide),?_⟩
    have total : 52 + (k-52) = k := Nat.add_sub_of_le (Nat.le_of_not_ge high)
    rw [Decimal.normal_interval _ (Nat.le_refl unit) (Nat.le_add_right unit unit)]
    exact (Nat.pow_add 2 52 (k-52)).symm.trans (congrArg (2^·) total)

theorem exact_power (bound : k ≤ 2097) :
    (ulpPower k).finiteUnits = some (false,2^k) := by
  obtain ⟨finite,exact⟩ := magnitude_valid bound
  rw [ulpPower,Number.fromMagnitude,dite_eq_left (Nat.le_of_lt finite),Number.finiteUnits]
  exact (ite_eq_left finite).trans (congrArg (fun n => some (false,n)) exact)

theorem not_nan (units : x.finiteUnits = some (s,u)) : x ≠ Number.nan := by
  intro eq;cases eq;cases units

theorem strict_self (bound : k ≤ 2097) :
    (ulpPower k).strictEqual (ulpPower k) = true :=
  (Number.strictEqual_self _).mpr (not_nan (exact_power bound))

theorem strict_nonzero (bound : k ≤ 2097) :
    (ulpPower k).strictEqual Number.posZero = false := by
  have amount := exact_power bound
  have positive : 0 < 2^k := Nat.pow_pos (by decide)
  have ne : ulpPower k ≠ .posZero := by
    intro eq
    rw [eq] at amount
    exact Nat.ne_of_gt positive (Prod.mk.inj (Option.some.inj amount)).2.symm
  have other : ulpPower k ≠ .negZero := by
    intro eq
    rw [eq] at amount
    cases (Prod.mk.inj (Option.some.inj amount)).1
  cases same : (ulpPower k).strictEqual Number.posZero with
  | false => rfl
  | true =>
    have found := (Number.strictEqual_iff ..).mp same
    rcases found.2.2 with eq | ⟨h,_⟩ | ⟨h,_⟩
    · exact False.elim (ne eq)
    · exact False.elim (ne h)
    · exact False.elim (other h)

theorem signs (input : x.finiteUnits = some (s,u)) : ObjectBox.sign x = s := by
  cases x with
  | nan => cases input
  | signed neg m =>
    rw [Number.finiteUnits] at input
    split at input
    next finite =>
      cases input
      exact (Values.Binary64.pack_fields s
        (Nat.lt_trans finite (by decide : infinity < Values.Binary64.signBit))).1
    next => cases input

theorem ratio_iff
    (left : x.finiteUnits = some (s,u)) (right : y.finiteUnits = some (t,v)) :
    ObjectBox.numeric true x y = some result ↔
      Decimal.Rounded (s != t) (u*v) (scale*scale) result := by
  have lhs : NumberOps.numerator (.number x) = some (Values.Binary64.signedCode s u) := by
    rw [NumberOps.numerator,left]; rfl
  have rhs : NumberOps.numerator (.number y) = some (Values.Binary64.signedCode t v) := by
    rw [NumberOps.numerator,right]; rfl
  rw [ObjectBox.numeric,lhs,rhs,signs left,signs right]
  have erase (b : Bool) (m : Nat) : (Values.Binary64.signedCode b m).natAbs = m := by
    cases b with
    | false => rfl
    | true => exact Int.natAbs_neg (m : Int)
  change Decimal.ofRatio (s != t)
    ((Values.Binary64.signedCode s u).natAbs * (Values.Binary64.signedCode t v).natAbs)
    (scale*scale) = some result ↔ _
  rw [erase,erase,Decimal.ofRatio_iff]

theorem exact_product
    (left : x.finiteUnits = some (false,u)) (right : y.finiteUnits = some (false,v))
    (output : z.finiteUnits = some (false,w)) (scaled : u*v = w*scale) :
    ObjectBox.numeric true x y = some z := by
  apply (ratio_iff left right).mpr
  have round := (Decimal.ofRatio_iff ..).mp (Decimal.finite_roundtrip output)
  exact round.equivalent (Nat.mul_pos scale_pos scale_pos)
    (by rw [scaled,Nat.mul_assoc])

end JsProof.Test262.GradualUnderflow

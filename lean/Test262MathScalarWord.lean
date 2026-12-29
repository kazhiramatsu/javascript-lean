import Test262MathExactCompute
import Test262MathDualInteger

/-!
Math.imul returns the exactly representable signed 32-bit integer congruent to the product of the truncated inputs. The intermediate product has no binary64 rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathScalar
open JsProof.Values
open Compound.ArithmeticNumber (unsigned signed truncate)
open MathExact (imul)

def word (x y : Number) : Nat := unsigned x * unsigned y % 2^32

theorem word_lt (x y : Number) : word x y < 2^32 :=
  Nat.mod_lt _ (by decide)

theorem cast_unsigned (x : Number) : (unsigned x : Int) = truncate x % (2^32 : Int) :=
  Objects.DataViews.residue_nat 4 _

theorem word_product (x y : Number) : (word x y : Int) = truncate x * truncate y % (2^32 : Int) := by
  rw [word,Int.natCast_emod,Int.natCast_mul,cast_unsigned,cast_unsigned]
  exact (Int.mul_emod _ _ _).symm

theorem signed_range (bound : w < 2^32) :
    -(2^31 : Int) ≤ signed w ∧ signed w < (2^31 : Int) ∧ signed w % (2^32 : Int) = (w:Int) := by
  have nonneg := Int.natCast_nonneg w
  have cap : (w:Int) < 2^32 := Int.ofNat_lt.mpr bound
  have modEq := Int.emod_eq_of_lt nonneg cap
  unfold signed
  split
  next low =>
    exact ⟨Int.le_trans (by decide) nonneg,Int.ofNat_lt.mpr low,modEq⟩
  next high =>
    have h : (2^31:Int) ≤ (w:Int) := Int.ofNat_le.mpr (Nat.le_of_not_gt high)
    exact ⟨Int.le_trans (by decide) (Int.sub_le_sub_right h (2^32)),
      Int.lt_trans (Int.sub_neg_of_lt cap) (by decide), (Int.sub_emod_right _ _).trans modEq⟩

theorem word_exact (x y : Number) :
    (signed (word x y)).natAbs ≤ 2^53 := by
  have q := signed_range (word_lt x y)
  exact Nat.le_trans (MathDual.within (b:=2^31) q.1 (Int.le_of_lt q.2.1)) (by decide)

structure Product (x y z : Number) : Prop where
  computed : MathExact.Computes [x,y] .imul z
  left : unsigned x < 2^32
  right : unsigned y < 2^32
  result : z = Number.ofInt (signed (word x y))
  lower : -(2^31:Int) ≤ signed (word x y)
  upper : signed (word x y) < (2^31:Int)
  residue : signed (word x y) % (2^32:Int) = truncate x * truncate y % (2^32:Int)
  represented : z.finiteUnits = some (decide (signed (word x y) < 0),
    (signed (word x y)).natAbs * 2^1074)

theorem product (x y : Number) : Product x y (imul x y) := by
  have q := signed_range (word_lt x y)
  exact ⟨.imul (MathExact.wordBound _) (MathExact.wordBound _),MathExact.wordBound x,
    MathExact.wordBound y,rfl,q.1,q.2.1,q.2.2.trans (word_product x y),Number.int_exact (word_exact x y)⟩

theorem commute (x y : Number) : imul x y = imul y x := by
  rw [imul,imul,Nat.mul_comm (unsigned x)]

theorem scaled_integer (i : Int) {k : Nat} (positive : 0 < k) :
    (i * (k:Int)).tdiv k = i := by
  have natural (n : Nat) : ((n:Int) * k).tdiv k = n :=
    congrArg Int.ofNat (Nat.mul_div_cancel n positive)
  cases i with
  | ofNat n => exact natural n
  | negSucc n =>
    rw [Int.negSucc_eq,← Int.natCast_succ,Int.neg_mul,Int.neg_tdiv,natural]

theorem truncated_integer (h : i.natAbs ≤ 2^53) : truncate (.ofInt i) = i := by
  rw [truncate,MathDual.units h]
  exact scaled_integer i NumberOps.scale_pos

theorem product_integer (a : i.natAbs ≤ 2^53) (b : j.natAbs ≤ 2^53) :
    signed (word (.ofInt i) (.ofInt j)) % (2^32:Int) = i*j % (2^32:Int) := by
  rw [(product (.ofInt i) (.ofInt j)).residue,truncated_integer a,truncated_integer b]

end JsProof.Test262.MathScalar

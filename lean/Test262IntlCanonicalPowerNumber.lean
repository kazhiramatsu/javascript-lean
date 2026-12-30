import ObjectCompoundPower
import Test262JSONDecimal
import Test262DecimalEquiv
import ObjectArraySearchWindow
import Test262Reflexivity

/-!
Math.pow(2,32) is implementation-approximated. Evaluate its negation
and the subsequent binary64 addition separately. The property read
depends only on ToLength of that sum. The all-zero arithmetic control
is not an assertion about an allowed quality of approximation.
-/
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalPower
open Values Objects


open Objects.Compound.Power (Engine ExactAt)
open ArraySearch (truncate toLength)
open NumberOps (scale)

def offset (pow : Number) : Option Number :=
  if pow.negate.finiteUnits.isSome then JSONDecimal.add pow.negate (.ofNat 1)
  else some pow.negate

def Safe (pow : Number) :=
  ∃ x, offset pow = some x ∧ toLength (truncate x) = 0

def answer (e : Engine) := e (.ofNat 2) (.ofNat 32)

theorem exactSum : offset (.ofNat (2^32)) = some (.ofInt (.negSucc 4294967294)) := by
  have left := Number.int_exact (z:=.negSucc 4294967295) (by decide)
  have right := Number.natural_exact (n:=1) (by decide)
  have target := Number.int_exact (z:=.negSucc 4294967294) (by decide)
  change (Number.ofNat (2^32)).negate.finiteUnits = some (true,4294967296*2^1074) at left
  rw [offset,left]
  change JSONDecimal.add (Number.ofNat (2^32)).negate (.ofNat 1) = _
  apply JSONDecimal.add_iff.mpr
  have l : NumberOps.numerator (.number (Number.ofNat (2^32)).negate) =
      some (-(Int.ofNat (4294967296*scale))) := by rw [NumberOps.numerator,left]; rfl
  have r : NumberOps.numerator (.number (.ofNat 1)) = some (Int.ofNat scale) := by
    rw [NumberOps.numerator,right,Nat.one_mul]; rfl
  refine ⟨_,_,l,r,?_⟩
  apply (Decimal.ofRatio_iff ..).mp
  exact Decimal.finite_roundtrip target

theorem exactSafe (e : Engine) (hyp : ExactAt e 2 32) : Safe (answer e) := by
  rw [answer,hyp]
  refine ⟨_,exactSum,?_⟩
  rw [ArraySearch.trunc_negative (by decide)]
  rfl

theorem special : Safe .nan ∧ Safe .posInfinity := by
  exact ⟨⟨.nan,rfl,rfl⟩,⟨.negInfinity,rfl,rfl⟩⟩

theorem control : offset .posZero = some (.ofNat 1) ∧ toLength (truncate (.ofNat 1)) = 1 := by
  refine ⟨?_,ArraySearch.length_nat (by decide)⟩
  change JSONDecimal.add Number.posZero.negate (.ofNat 1) = _
  apply JSONDecimal.add_iff.mpr
  have r := Number.natural_exact (n:=1) (by decide)
  have exactOne : NumberOps.numerator (.number (.ofNat 1)) = some (Int.ofNat scale) := by
    rw [NumberOps.numerator,r,Nat.one_mul]; rfl
  refine ⟨0,_,rfl,exactOne,?_⟩
  apply (Decimal.ofRatio_iff ..).mp
  exact Decimal.finite_roundtrip r

def tenth : Number := .ofBits 0x3ff4cccccccccccd

theorem fraction : JSONDecimal.Converts ⟨false,13,-1⟩ tenth ∧ toLength (truncate tenth) = 1 := by
  exact ⟨JSONDecimal.convert_iff.mp (by kernel_rfl),by kernel_rfl⟩

end JsProof.Test262.IntlCanonicalPower

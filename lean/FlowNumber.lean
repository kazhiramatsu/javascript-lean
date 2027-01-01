import FlowSyntax
import NumberArithmetic

/-!
ECMA-262 §§6.1.6.1 and 7.2.13. The binary64 implementation reused here
rounds exact ratios once. Mixed ordering compares integers in units of
2^(-1074), including when converting the BigInt to Number would overflow.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Flow
open Values (Number)

def number (x : Number) : Val := .primitive (.number x)

namespace Numeric
open Test262 Test262.Compound

def complement (x : Number) : Number :=
  .ofInt (-(BinaryArithmetic.signed (BinaryArithmetic.unsigned x)) - 1)

def arithmetic (op : Binary) (x y : Number) : Option Number :=
  match op with
  | .add => BinaryArithmetic.sum x y
  | .sub => BinaryArithmetic.sum x y.negate
  | .mul => BinaryArithmetic.product x y
  | .div => BinaryArithmetic.quotient x y
  | .rem => BinaryArithmetic.remainder x y
  | .exp => NumberExponent.run x y
  | .shl => BinaryArithmetic.run x y .shl
  | .shr => BinaryArithmetic.run x y .shr
  | .ushr => BinaryArithmetic.run x y .ushr
  | .band => BinaryArithmetic.run x y .band
  | .bxor => BinaryArithmetic.run x y .bxor
  | .bor => BinaryArithmetic.run x y .bor
  | _ => none

def binary (op : Binary) (x y : Number) : Option (Exit Val) :=
  match op with
  | .lt => some (.ok (flag (x.lt y)))
  | .le => some (.ok (flag (x.le y)))
  | .gt => some (.ok (flag (x.gt y)))
  | .ge => some (.ok (flag (x.ge y)))
  | _ => (arithmetic op x y).map fun n => .ok (number n)

/-- None here is the unordered result of IsLessThan. It makes each
of the four comparison operators return false, even <= and >=. -/
def mixedLess (bigFirst : Bool) (z : Int) (x : Number) : Option Bool :=
  if x.isNaN then none else
  match NumberOps.numerator (.number x) with
  | none => some (if bigFirst then decide (x = .posInfinity) else decide (x = .negInfinity))
  | some n =>
    let a := z * (NumberOps.scale : Int)
    some (if bigFirst then decide (a < n) else decide (n < a))

def mixed (op : Binary) (bigFirst : Bool) (z : Int) (x : Number) : Option (Exit Val) :=
  match op with
  | .lt => some (.ok (flag (decide (mixedLess bigFirst z x = some true))))
  | .gt => some (.ok (flag (decide (mixedLess (!bigFirst) z x = some true))))
  | .le => some (.ok (flag (decide (mixedLess (!bigFirst) z x = some false))))
  | .ge => some (.ok (flag (decide (mixedLess bigFirst z x = some false))))
  | .add | .sub | .mul | .div | .rem | .exp | .shl | .shr | .ushr | .band | .bxor | .bor => some (.error .typeError)
  | _ => none

variable {x y out : Number} {n d : Int}

theorem mixed_finite (z : Int) (finite : NumberOps.numerator (.number x) = some n) :
    mixedLess true z x = some (decide (z * (NumberOps.scale : Int) < n)) ∧
    mixedLess false z x = some (decide (n < z * (NumberOps.scale : Int))) := by
  have ok : x.isNaN = false := by cases x <;> first | rfl | contradiction
  rw [mixedLess,mixedLess,ok,finite]
  exact ⟨rfl,rfl⟩

theorem mixed_exact (z : Int) (exactly : NumberOps.Exact (.number x) n) :
    mixedLess true z x = some (decide (z < n)) ∧
    mixedLess false z x = some (decide (n < z)) := by
  obtain ⟨a,b⟩ := mixed_finite z exactly
  have pos : (0 : Int) < NumberOps.scale := Int.natCast_pos.mpr NumberOps.scale_pos
  rw [a,b]
  constructor <;> apply congrArg some <;> apply Bool.eq_iff_iff.mpr <;>
    rw [decide_eq_true_eq,decide_eq_true_eq,Int.mul_lt_mul_right pos]

theorem division_rounded (a : NumberOps.numerator (.number x) = some n)
    (b : NumberOps.numerator (.number y) = some d) (nz : y.isZero = false)
    (ok : arithmetic .div x y = some out) :
    Decimal.Rounded (ObjectBox.sign x != ObjectBox.sign y) n.natAbs d.natAbs out :=
  BinaryArithmetic.division_rounded a b nz ok

theorem remainder_rounded (a : NumberOps.numerator (.number x) = some n)
    (b : NumberOps.numerator (.number y) = some d) (nx : x.isZero = false)
    (ny : y.isZero = false) (ok : arithmetic .rem x y = some out) :
    Decimal.Rounded (ObjectBox.sign x) (n.natAbs % d.natAbs) NumberOps.scale out :=
  BinaryArithmetic.remainder_rounded a b nx ny ok

end Numeric
end JsProof.Flow

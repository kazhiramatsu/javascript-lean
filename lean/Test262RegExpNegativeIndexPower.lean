import Test262NumberSurfaceConstants
import ObjectCompoundPower
import Test262CompoundNumbers
import ObjectRegExpOffset

/-! Math.pow at non-special finite arguments is implementation-approximated.
Keep the engine premise separate from the signed operations and the
RegExpBuiltinExec start position. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpNegativeIndex
open Objects
open Values (Text Number)
open Objects.Compound.Power (Engine Inputs ExactAt)
open JsProof.Test262.Compound.ArithmeticNumber (sum product)

inductive Exponent where
  | low
  | high
  deriving Repr, Lean.ToExpr

def Exponent.n : Exponent → Nat
  | .low => 32
  | .high => 40

def Exact (engine : Engine) := ExactAt engine 2 32 ∧ ExactAt engine 2 40

theorem represented (e : Exponent) : Inputs 2 e.n := by
  refine ⟨Number.natural_exact (by decide), Number.natural_exact ?_,Number.natural_exact ?_⟩
  · cases e <;> decide
  · cases e <;> decide

theorem exact_power (ok : Exact engine) (e : Exponent) :
    ExactAt engine 2 e.n := by
  cases e with
  | low => exact ok.1
  | high => exact ok.2

inductive Arithmetic where
  | negative
  | nextNegative
  | twiceNegative
  deriving Repr, Lean.ToExpr

def Arithmetic.apply (x : Number) : Arithmetic → Option Number
  | .negative => some x.negate
  | .nextNegative => do return (← sum x (.ofNat 1)).negate
  | .twiceNegative => product x.negate (.ofNat 2)

inductive Offset where
  | constant (n : Nat)
  | power (e : Exponent) (a : Arithmetic)
  | maximum
  deriving Repr, Lean.ToExpr

def Offset.eval : Offset → Option Number
  | .constant n => if n ≤ 2^53 then some (Number.ofNat n).negate else none
  | .power e a => a.apply (.ofNat (2^e.n))
  | .maximum => some NumberSurface.Constant.maximum.value.negate

inductive ValueAt (engine : Engine) : Offset → Number → Prop where
  | constant : Objects.Compound.Power.represents n →
      ValueAt engine (.constant n) (Number.ofNat n).negate
  | power {e : Exponent} {a : Arithmetic} : Inputs 2 e.n → a.apply (engine (.ofNat 2) (.ofNat e.n)) = some v →
      ValueAt engine (.power e a) v
  | maximum : NumberSurface.Constant.maximum.value.isFinite = true →
      (∀ x : Number, x.isFinite = true → x.le NumberSurface.Constant.maximum.value = true) →
      ValueAt engine .maximum NumberSurface.Constant.maximum.value.negate

theorem evaluated {x : Offset} (ok : x.eval = some v) (eng : Exact engine) :
    ValueAt engine x v := by
  cases x with
  | constant n =>
    change (if n ≤ 2^53 then some (Number.ofNat n).negate else none) = some v at ok
    split at ok
    next bound => cases ok; exact .constant (Number.natural_exact bound)
    next => cases ok
  | power e a =>
    refine .power (represented e) ?_
    have good := exact_power eng e
    unfold ExactAt at good
    rw [good]
    exact ok
  | maximum => cases ok; exact .maximum NumberSurface.extrema.1 NumberSurface.maximum

def isNegative : Number → Bool
  | .signed true _ => true
  | _ => false

theorem starts_zero (neg : isNegative v = true) (code : RegExpCore.Code) : code.start v = 0 := by
  cases v with
  | nan => cases neg
  | signed sign m =>
    cases sign with
    | false => cases neg
    | true => exact RegExpCore.signed_start code m

end JsProof.Test262.RegExpNegativeIndex

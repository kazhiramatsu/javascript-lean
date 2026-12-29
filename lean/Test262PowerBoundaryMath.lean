import Test262PowerBoundaryChoice

/-!
Arithmetic of the three Script families. In the maximum expression the subtraction happens before either multiplication. The plain overflow comparisons are independent of the power choices. Lowering just the scale factor makes the final overflowing product equal to the greatest finite magnitude for either sign.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PowerBoundary
open Values (Text Number)
open GradualUnderflow (magnitude ulpPower exact_power)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

def signed (negative : Bool) (x : Number) := if negative then x.negate else x

inductive Form where
  | plain (negative : Bool)
  | large (negative : Bool)
  | maximum
  | overflow (negative : Bool)
  deriving DecidableEq, Lean.ToExpr

def Form.calls : Form → List Exponent
  | .plain _ => []
  | .large _ => [.low,.scale]
  | .maximum | .overflow _ => [.high,.scale]

def left (negative : Bool) (x : Number) :=
  ObjectBox.numeric true (signed negative (.ofNat 1)) x

def value (answer : Answer) : Form → Option Number
  | .plain false => ObjectBox.numeric true huge (.ofNat 2)
  | .plain true => ObjectBox.numeric true huge.negate (.ofNat 3)
  | .large neg => do
    let n ← left neg (answer .low)
    ObjectBox.numeric true n (answer .scale)
  | .maximum => do
    let base ← ObjectBox.numeric false (answer .high) (Number.ofNat 1).negate
    let n ← left false base
    ObjectBox.numeric true n (answer .scale)
  | .overflow neg => do
    let n ← left neg (answer .high)
    ObjectBox.numeric true n (answer .scale)

theorem agreed (same : ∀ e, a e = b e) (f : Form) : value a f = value b f := by
  cases f with
  | plain sign => cases sign <;> rfl
  | large sign => rw [value,value,same .low,same .scale]
  | maximum | overflow => rw [value,value,same .high,same .scale]

def largeValue := ulpPower (1074+1023)
def lowerValue := Number.fromMagnitude false (magnitude (1074+1023) - 1)

theorem lower_adjacent : largeValue.bits.toNat = lowerValue.bits.toNat + 1 :=
  by kernel_rfl

theorem largest : value ideal .maximum = some Decimal.maxValue := by kernel_rfl

theorem ideal_large (negative : Bool) :
    value ideal (.large negative) = some (signed negative largeValue) := by
  cases negative <;> kernel_rfl

theorem ideal_overflow (negative : Bool) :
    value ideal (.overflow negative) = some (signed negative .posInfinity) := by
  cases negative <;> kernel_rfl

theorem nearby_large (negative : Bool) :
    value adjacent (.large negative) = some (signed negative lowerValue) := by
  cases negative <;> kernel_rfl

theorem nearby_finite (negative : Bool) :
    value adjacent (.overflow negative) = some (signed negative Decimal.maxValue) := by
  cases negative <;> kernel_rfl

theorem changed_large (negative : Bool) :
    (signed negative lowerValue).strictEqual (signed negative largeValue) = false := by
  cases negative <;> kernel_rfl

theorem changed_overflow (negative : Bool) :
    (signed negative Decimal.maxValue).strictEqual (signed negative .posInfinity) = false := by
  cases negative <;> kernel_rfl

theorem plain (a : Answer) (negative : Bool) :
    value a (.plain negative) = some (signed negative .posInfinity) := by
  cases negative with
  | false => exact positive_overflow
  | true => exact negative_overflow

end JsProof.Test262.PowerBoundary

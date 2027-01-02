import FlowNumber
import Test262CompoundNumbers

/-!
The pinned profile defines arithmetic in Test262CompoundNumbers. Today the
module verifier can import the arithmetic without the profile's object realm.
The current source tree exports the shared definitions directly. Check both
trees with the same statements and compare functions, including
the unsupported-exponent case. No host floating point is involved.
-/
set_option Elab.async false
namespace JsProof.JSCert.Registered.Numbers
open Values Test262.Compound

theorem bitwise (f : Bool → Bool → Bool) (width x y : Nat) :
    BinaryArithmetic.bitwise f width x y = ArithmeticNumber.bitwise f width x y := by
  induction width generalizing x y with
  | zero => rfl
  | succ w ih =>
    first
    | rw [BinaryArithmetic.bitwise, ArithmeticNumber.bitwise, ih]
    | rfl

theorem binary (x y : Number) (op : Objects.Compound.Binary) :
    BinaryArithmetic.run x y op = ArithmeticNumber.run x y op := by
  cases op with
  | band | bxor | bor =>
    first
    | rw [BinaryArithmetic.run, ArithmeticNumber.run, bitwise]; rfl
    | rfl
  | _ => rfl

/-- Power-derived string keys subtract an integer through the raw
    addition helper, before any compound-operator dispatch. -/
theorem sum (x y : Number) :
    BinaryArithmetic.sum x y = ArithmeticNumber.sum x y := rfl

/-- Array.includes traps and exact Math terms call these helpers directly.
    Their proofs include the partial results of both operations. -/
theorem product (x y : Number) :
    BinaryArithmetic.product x y = ArithmeticNumber.product x y := rfl

theorem quotient (x y : Number) :
    BinaryArithmetic.quotient x y = ArithmeticNumber.quotient x y := rfl

/-- Eager iterator callbacks use the remainder helper directly. -/
theorem rawRemainder (x y : Number) :
    BinaryArithmetic.remainder x y = ArithmeticNumber.remainder x y := rfl

theorem truncate (x : Number) :
    BinaryArithmetic.truncate x = ArithmeticNumber.truncate x := rfl

theorem unsigned (x : Number) :
    BinaryArithmetic.unsigned x = ArithmeticNumber.unsigned x := rfl

theorem signed (n : Nat) :
    BinaryArithmetic.signed n = ArithmeticNumber.signed n := rfl

theorem add (x y : Number) :
    Flow.Numeric.arithmetic .add x y = ArithmeticNumber.run x y .add := rfl

theorem subtract (x y : Number) :
    Flow.Numeric.arithmetic .sub x y = ArithmeticNumber.run x y .sub := rfl

theorem multiply (x y : Number) :
    Flow.Numeric.arithmetic .mul x y = ArithmeticNumber.run x y .mul := rfl

theorem divide (x y : Number) :
    Flow.Numeric.arithmetic .div x y = ArithmeticNumber.run x y .div := rfl

theorem remainder (x y : Number) :
    Flow.Numeric.arithmetic .rem x y = ArithmeticNumber.run x y .mod := rfl

end JsProof.JSCert.Registered.Numbers

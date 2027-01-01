import FlowNumber
import Test262CompoundNumbers

/-!
The pinned profile defines arithmetic in Test262CompoundNumbers. Today the
module verifier can import the arithmetic without the profile's object realm.
Check both libraries in a single environment and compare functions, including
the unsupported-exponent case. No host floating point is involved.
-/
set_option Elab.async false
namespace JsProof.JSCert.Registered.Numbers
open Values Test262.Compound

theorem bitwise (f : Bool → Bool → Bool) (width x y : Nat) :
    BinaryArithmetic.bitwise f width x y = ArithmeticNumber.bitwise f width x y := by
  induction width generalizing x y with
  | zero => rfl
  | succ w ih => rw [BinaryArithmetic.bitwise, ArithmeticNumber.bitwise, ih]

theorem binary (x y : Number) (op : Objects.Compound.Binary) :
    BinaryArithmetic.run x y op = ArithmeticNumber.run x y op := by
  cases op with
  | band | bxor | bor => rw [BinaryArithmetic.run, ArithmeticNumber.run, bitwise]; rfl
  | _ => rfl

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

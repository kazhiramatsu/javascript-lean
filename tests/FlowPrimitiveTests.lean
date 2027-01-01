import FlowPrimitive
import Test262Reflexivity

/-! Symbolic integer reductions and kernel checks at IEEE-754 and JS boundaries. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

#print axioms JsProof.Flow.truth
#print axioms JsProof.Flow.nullish
#print axioms JsProof.Flow.shortCircuit
#print axioms JsProof.Flow.strictEqual
#print axioms JsProof.Flow.unary
#print axioms JsProof.Flow.binary
#print axioms JsProof.Flow.textLess
#print axioms JsProof.Flow.strict_self
#print axioms JsProof.Flow.concatenate
#print axioms JsProof.Flow.div_big
#print axioms JsProof.Flow.rem_big
#print axioms JsProof.Flow.signed_remainder
#print axioms JsProof.Flow.Bridge.controls
#print axioms JsProof.Flow.Bridge.roundtrip
#print axioms JsProof.Flow.Bridge.truth_value
#print axioms JsProof.Flow.Bridge.strict_value
#print axioms JsProof.Flow.Bridge.projection
#print axioms JsProof.Flow.Bridge.arithmetic
#print axioms JsProof.Flow.Numeric.arithmetic
#print axioms JsProof.Flow.Numeric.binary
#print axioms JsProof.Flow.Numeric.mixedLess
#print axioms JsProof.Flow.Numeric.mixed
#print axioms JsProof.Flow.Numeric.mixed_finite
#print axioms JsProof.Flow.Numeric.mixed_exact
#print axioms JsProof.Flow.Numeric.division_rounded
#print axioms JsProof.Flow.Numeric.remainder_rounded

namespace JsProof.Flow.PrimitiveTests
open Values (Number)

example (x y : Int) : binary .add (big x) (big y) = some (.ok (big (x+y))) := rfl
example (x y : Int) : binary .sub (big x) (big y) = some (.ok (big (x-y))) := rfl
example (x y : Int) : binary .mul (big x) (big y) = some (.ok (big (x*y))) := rfl
example (x : Int) : unary .neg (big x) = some (.ok (big (-x))) := rfl
example (x : Int) : binary .div (big x) (big 0) = some (.error .rangeError) := rfl
example (x : Int) : binary .rem (big x) (big 0) = some (.error .rangeError) := rfl
example : binary .div (big (-7)) (big 3) = some (.ok (big (-2))) := by kernel_rfl
example : binary .rem (big (-7)) (big 3) = some (.ok (big (-1))) := by kernel_rfl
example : binary .rem (big 7) (big (-3)) = some (.ok (big 1)) := by kernel_rfl
example : binary .rem (big (-6)) (big (-3)) = some (.ok (big 0)) := by kernel_rfl

example : shortCircuit .coalesce .undef = some true := rfl
example : shortCircuit .coalesce (.primitive .null) = some true := rfl
example : shortCircuit .coalesce (big 0) = some false := rfl
example : shortCircuit .orOp (number .nan) = some true := rfl
example : shortCircuit .andOp (text []) = some false := rfl
example : shortCircuit .andOp (.symbol 0) = some true := rfl
example (x y) : binary .orOp x y = none := rfl
example (x) : unary .voidOp x = some (.ok .undef) := rfl
example : unary .not (.object 0) = some (.ok (flag false)) := rfl

example : binary .eq (.object 4) (.object 4) = some (.ok (flag true)) := rfl
example : binary .ne (.symbol 4) (.symbol 5) = some (.ok (flag true)) := rfl
example : binary .eq (.object 4) (.symbol 4) = some (.ok (flag false)) := rfl
example : binary .eq (flag true) (num 1) = some (.ok (flag false)) := rfl
example : binary .eq (num 0) (big 0) = some (.ok (flag false)) := rfl
example : binary .eq (number .posZero) (number .negZero) = some (.ok (flag true)) := rfl
example : binary .eq (number .nan) (number .nan) = some (.ok (flag false)) := rfl
example : binary .ge (number .nan) (big 0) = some (.ok (flag false)) := rfl
example : binary .le (num 1) (number .nan) = some (.ok (flag false)) := by kernel_rfl
example : binary .lt (num (2^53)) (big (2^53+1)) = some (.ok (flag true)) := by kernel_rfl
example : binary .gt (big (2^1024)) (number .posInfinity) = some (.ok (flag false)) := by kernel_rfl
example : binary .ge (number .negInfinity) (big (-(2^1024))) = some (.ok (flag false)) :=
  by kernel_rfl

example : unary .neg (.primitive .null) = some (.ok (number .negZero)) := rfl
example : unary .neg (.symbol 0) = some (.error .typeError) := rfl
example : binary .add (big 1) (num 2) = some (.error .typeError) := rfl
example : binary .div (flag true) (big 0) = some (.error .typeError) := rfl
example : binary .lt (text [0xd800,0xdc00]) (text [0xe000]) = some (.ok (flag true)) := rfl
example : binary .gt (text [65,66]) (text [65]) = some (.ok (flag true)) := rfl
example : binary .add (text [0xd800]) (text [0xdc00]) = some (.ok (text [0xd800,0xdc00])) :=
  by kernel_rfl
example : binary .add (text [0x10000]) (text []) = none := by kernel_rfl
example : binary .add (.object 1) (.symbol 2) = none := rfl
example : binary .sub (text [49]) (num 1) = none := rfl
example : binary .lt (text [49]) (big 1) = none := rfl

-- Number division by zero and invalid operations are normal completions.
example : binary .div (num 1) (number .negZero) = some (.ok (number .negInfinity)) :=
  by kernel_rfl
example : binary .div (num 0) (num 0) = some (.ok (number .nan)) := by kernel_rfl
example : binary .mul (number .negZero) (number .posInfinity) = some (.ok (number .nan)) :=
  by kernel_rfl
example : binary .sub .undef (num 1) = some (.ok (number .nan)) := by kernel_rfl
example : binary .add (flag true) (flag true) = some (.ok (num 2)) := by kernel_rfl
example : binary .rem (number (.ofInt (-6))) (num 3) = some (.ok (number .negZero)) :=
  by kernel_rfl
example : binary .div (num 1) (num 3) = some (.ok (number (.ofBits 0x3fd5555555555555))) :=
  by kernel_rfl
example : binary .add (num (2^53)) (num 1) = some (.ok (num (2^53))) := by kernel_rfl

end JsProof.Flow.PrimitiveTests

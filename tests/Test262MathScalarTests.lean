import Test262MathScalar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathScalar.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : MathSpecial.magnitude Number.negZero = Number.posZero := by rfl
example (x y : Number) : (MathExact.imul x y).isNaN = false := by
  rw [MathExact.imul]
  exact MathDual.numeric (word_exact x y)

example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0xFFFFFFFF,3),-3,'word');" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0xFFFFFFFF,3),3,'word');" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),0);assert.sameValue(Math.imul(0xFFFFFFFF,3),-3,'word');" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0xG,3),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0xffq,3),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0x100000000,3),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0x,3),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(-2),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-),2e-9);assert.sameValue(Math.trunc(-.7),-0);assert.sameValue(Math.imul(0xFFFFFFFF,3),-3,'word');" = none := by kernel_rfl
example : inspect "assert.sameValue(Math.abs(-2e-9),2e-9);assert.sameValue(Math.floor(-.7),-0);assert.sameValue(Math.imul(0xFFFFFFFF,3),-3,'word');" = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl
example : inspect "assert.sameValue(Math.imul(-1,2147483648),-2147483648);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.imul(2147483647,2147483647),1);" = some true := by kernel_rfl
example : inspect "assert.sameValue(Math.trunc(-Infinity),-Infinity);" = some true := by kernel_rfl

end JsProof.Test262.MathScalar.Tests

#print axioms JsProof.Test262.MathScalar.word
#print axioms JsProof.Test262.MathScalar.word_lt
#print axioms JsProof.Test262.MathScalar.cast_unsigned
#print axioms JsProof.Test262.MathScalar.word_product
#print axioms JsProof.Test262.MathScalar.signed_range
#print axioms JsProof.Test262.MathScalar.word_exact
#print axioms JsProof.Test262.MathScalar.Product
#print axioms JsProof.Test262.MathScalar.product
#print axioms JsProof.Test262.MathScalar.commute
#print axioms JsProof.Test262.MathScalar.scaled_integer
#print axioms JsProof.Test262.MathScalar.truncated_integer
#print axioms JsProof.Test262.MathScalar.product_integer
#print axioms JsProof.Test262.MathScalar.absolute_zero
#print axioms JsProof.Test262.MathScalar.region_abs
#print axioms JsProof.Test262.MathScalar.absolute
#print axioms JsProof.Test262.MathScalar.trunc_units
#print axioms JsProof.Test262.MathScalar.trunc_zero
#print axioms JsProof.Test262.MathScalar.Call
#print axioms JsProof.Test262.MathScalar.Call.result
#print axioms JsProof.Test262.MathScalar.Executes
#print axioms JsProof.Test262.MathScalar.executes_iff
#print axioms JsProof.Test262.MathScalar.Assertion
#print axioms JsProof.Test262.MathScalar.Program
#print axioms JsProof.Test262.MathScalar.Checked
#print axioms JsProof.Test262.MathScalar.check
#print axioms JsProof.Test262.MathScalar.check_iff
#print axioms JsProof.Test262.MathScalar.Tokens
#print axioms JsProof.Test262.MathScalar.Hex
#print axioms JsProof.Test262.MathScalar.consume
#print axioms JsProof.Test262.MathScalar.Digits
#print axioms JsProof.Test262.MathScalar.digit_limit
#print axioms JsProof.Test262.MathScalar.consume_iff
#print axioms JsProof.Test262.MathScalar.Digits.bound
#print axioms JsProof.Test262.MathScalar.hex
#print axioms JsProof.Test262.MathScalar.hex_safe
#print axioms JsProof.Test262.MathScalar.item
#print axioms JsProof.Test262.MathScalar.scan
#print axioms JsProof.Test262.MathScalar.lex
#print axioms JsProof.Test262.MathScalar.method
#print axioms JsProof.Test262.MathScalar.statement
#print axioms JsProof.Test262.MathScalar.statements
#print axioms JsProof.Test262.MathScalar.parse
#print axioms JsProof.Test262.MathScalar.approved
#print axioms JsProof.Test262.MathScalar.Runs
#print axioms JsProof.Test262.MathScalar.approved_iff
#print axioms JsProof.Test262.MathScalar.Pass
#print axioms JsProof.Test262.MathScalar.verified
#print axioms JsProof.Test262.MathScalar.Pass.replay
#print axioms JsProof.Test262.MathScalar.Checked.each
#print axioms JsProof.Test262.MathScalar.Pass.each

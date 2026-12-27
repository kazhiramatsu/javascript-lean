import Test262BigIntWidth
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntWidth.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bits_left_first : checked r#"assert.throws(RangeError,function(){BigInt.asIntN(-1,'not an integer');});"# = some true := by kernel_rfl

theorem bits_top : checked r#"assert.throws(RangeError,function(){BigInt.asIntN(9007199254740992,0n);});"# = some true := by kernel_rfl

theorem bits_infinite : checked r#"assert.throws(RangeError,function(){BigInt.asIntN(-Infinity,0n);});assert.throws(RangeError,function(){BigInt.asIntN(Infinity,'x');});"# = some true := by kernel_rfl

theorem bits_truncate : checked r#"assert.sameValue(BigInt.asIntN(-0.9,1n),0n);assert.sameValue(BigInt.asUintN(3.9,11n),3n);"# = some true := by kernel_rfl

theorem bits_string : checked r#"assert.sameValue(BigInt.asIntN('0x04',13n),-3n);assert.sameValue(BigInt.asUintN('foo',2n),0n);"# = some true := by kernel_rfl

theorem bits_bad_type : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(0n,0n);});assert.throws(TypeError,function(){BigInt.asIntN(Symbol(),0n);});"# = some true := by kernel_rfl

theorem bits_undefined : checked r#"assert.sameValue(BigInt.asIntN(undefined,1n),0n);assert.sameValue(BigInt.asUintN(NaN,1n),0n);"# = some true := by kernel_rfl

theorem bits_primitive : checked r#"assert.sameValue(BigInt.asIntN(true,1n),-1n);assert.sameValue(BigInt.asIntN(false,1n),0n);"# = some true := by kernel_rfl

theorem bits_wrong_order : checked r#"assert.throws(SyntaxError,function(){BigInt.asIntN(-1,'x');});"# = some false := by kernel_rfl

theorem bits_negative_fraction : checked r#"assert.throws(RangeError,function(){BigInt.asIntN(-0.5,1n);});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.bits_left_first
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_top
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_infinite
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_truncate
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_string
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_bad_type
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_undefined
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_primitive
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_wrong_order
#print axioms JsProof.Test262.BigIntWidth.Controls.bits_negative_fraction

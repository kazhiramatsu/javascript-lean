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

theorem range_zero : checked r#"assert.sameValue(BigInt.asIntN(0,-39n),0n);assert.sameValue(BigInt.asUintN(0,123n),0n);"# = some true := by kernel_rfl

theorem range_sign : checked r#"assert.sameValue(BigInt.asIntN(1,1n),-1n);assert.sameValue(BigInt.asUintN(1,-1n),1n);"# = some true := by kernel_rfl

theorem range_tie : checked r#"assert.sameValue(BigInt.asIntN(8,128n),-128n);assert.sameValue(BigInt.asUintN(8,-128n),128n);"# = some true := by kernel_rfl

theorem range_cross : checked r#"assert.sameValue(BigInt.asIntN(64,0x10000000000000001n),1n);assert.sameValue(BigInt.asUintN(64,-1n),18446744073709551615n);"# = some true := by kernel_rfl

theorem range_65 : checked r#"assert.sameValue(BigInt.asIntN(65,0x10000000000000000n),-18446744073709551616n);"# = some true := by kernel_rfl

theorem range_large : checked r#"assert.sameValue(BigInt.asIntN(4097,-3n),-3n);assert.sameValue(BigInt.asUintN(4097,3n),3n);"# = some true := by kernel_rfl

theorem range_unsigned_wrong : checked r#"assert.sameValue(BigInt.asUintN(8,0xffn),-1n);"# = some false := by kernel_rfl

theorem range_signed_wrong : checked r#"assert.sameValue(BigInt.asIntN(8,0x80n),128n);"# = some false := by kernel_rfl

theorem range_zero_wrong : checked r#"assert.sameValue(BigInt.asIntN(0,1n),1n);"# = some false := by kernel_rfl

theorem range_unsigned_value : checked r#"assert.sameValue(BigInt.asUintN(64,-1n),0n);"# = some false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.range_zero
#print axioms JsProof.Test262.BigIntWidth.Controls.range_sign
#print axioms JsProof.Test262.BigIntWidth.Controls.range_tie
#print axioms JsProof.Test262.BigIntWidth.Controls.range_cross
#print axioms JsProof.Test262.BigIntWidth.Controls.range_65
#print axioms JsProof.Test262.BigIntWidth.Controls.range_large
#print axioms JsProof.Test262.BigIntWidth.Controls.range_unsigned_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.range_signed_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.range_zero_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.range_unsigned_value

import Test262BigIntConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BigIntConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem round_plus : checked r#"assert.sameValue(BigInt('9007199254740993'),9007199254740993n);assert.sameValue(BigInt(9007199254740993),9007199254740992n);"# = some true := by kernel_rfl

theorem round_minus : checked r#"assert.sameValue(BigInt('-9007199254740993'),-9007199254740993n);assert.sameValue(BigInt(-9007199254740993),-9007199254740992n);"# = some true := by kernel_rfl

theorem round_below : checked r#"assert.sameValue(BigInt(Number.MAX_SAFE_INTEGER + 2),9007199254740992n);"# = some true := by kernel_rfl

theorem round_above : checked r#"assert.sameValue(BigInt(-Number.MAX_SAFE_INTEGER - 4),-9007199254740996n);"# = some true := by kernel_rfl

theorem round_wrong : checked r#"assert.sameValue(BigInt(9007199254740993),9007199254740993n);"# = some false := by kernel_rfl

theorem round_wrong_text : checked r#"assert.sameValue(BigInt('9007199254740993'),9007199254740992n);"# = some false := by kernel_rfl

theorem round_sign : checked r#"assert.sameValue(BigInt(-0),0n);assert.sameValue(BigInt(true),1n);assert.sameValue(BigInt(false),0n);assert.sameValue(BigInt(-127n),-127n);"# = some true := by kernel_rfl

theorem round_type : checked r#"assert.throws(TypeError,function(){BigInt(Symbol());});assert.throws(TypeError,function(){BigInt(null);});assert.throws(TypeError,function(){BigInt(undefined);});"# = some true := by kernel_rfl

theorem round_not_number : checked r#"assert.throws(RangeError,function(){BigInt(.1);});assert.throws(RangeError,function(){BigInt(Number.MIN_VALUE);});assert.throws(RangeError,function(){BigInt(NaN);});"# = some true := by kernel_rfl

theorem round_nan_wrong : checked r#"assert.throws(SyntaxError,function(){BigInt(Infinity);});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Controls

#print axioms JsProof.Test262.BigIntConversion.Controls.round_plus
#print axioms JsProof.Test262.BigIntConversion.Controls.round_minus
#print axioms JsProof.Test262.BigIntConversion.Controls.round_below
#print axioms JsProof.Test262.BigIntConversion.Controls.round_above
#print axioms JsProof.Test262.BigIntConversion.Controls.round_wrong
#print axioms JsProof.Test262.BigIntConversion.Controls.round_wrong_text
#print axioms JsProof.Test262.BigIntConversion.Controls.round_sign
#print axioms JsProof.Test262.BigIntConversion.Controls.round_type
#print axioms JsProof.Test262.BigIntConversion.Controls.round_not_number
#print axioms JsProof.Test262.BigIntConversion.Controls.round_nan_wrong

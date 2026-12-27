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

theorem integer_zero : checked r#"assert.throws(SyntaxError,function(){BigInt.asIntN(0,'1n');});assert.throws(TypeError,function(){BigInt.asIntN(0,1);});"# = some true := by kernel_rfl

theorem integer_omitted : checked r#"assert.throws(TypeError,function(){BigInt.asIntN();});assert.throws(TypeError,function(){BigInt.asIntN(0);});"# = some true := by kernel_rfl

theorem integer_exact : checked r#"assert.sameValue(BigInt.asUintN(64,'9007199254740993'),9007199254740993n);"# = some true := by kernel_rfl

theorem integer_number : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(64,9007199254740993);});"# = some true := by kernel_rfl

theorem integer_syntax : checked r#"assert.throws(SyntaxError,function(){BigInt.asIntN(4,'-0x10');});assert.throws(SyntaxError,function(){BigInt.asIntN(4,'1.0');});"# = some true := by kernel_rfl

theorem integer_leading : checked r#"assert.sameValue(BigInt.asUintN(5,'+0012'),12n);assert.sameValue(BigInt.asUintN(8,'0O377'),255n);"# = some true := by kernel_rfl

theorem integer_wrong : checked r#"assert.throws(TypeError,function(){BigInt.asIntN(0,'0b2');});"# = some false := by kernel_rfl

theorem integer_wrong_number : checked r#"assert.throws(SyntaxError,function(){BigInt.asIntN(3,1);});"# = some false := by kernel_rfl

theorem integer_wrong_precision : checked r#"assert.sameValue(BigInt.asUintN(64,'9007199254740993'),9007199254740992n);"# = some false := by kernel_rfl

theorem integer_wrong_radix : checked r#"assert.sameValue(BigInt.asUintN(8,'012'),10n);"# = some false := by kernel_rfl

end JsProof.Test262.BigIntWidth.Controls

#print axioms JsProof.Test262.BigIntWidth.Controls.integer_zero
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_omitted
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_exact
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_number
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_syntax
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_leading
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_wrong
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_wrong_number
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_wrong_precision
#print axioms JsProof.Test262.BigIntWidth.Controls.integer_wrong_radix

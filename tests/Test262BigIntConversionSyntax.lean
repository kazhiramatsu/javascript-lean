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

theorem syntax_decimal : checked r#"assert.throws(SyntaxError,function(){BigInt('1.0');});assert.throws(SyntaxError,function(){BigInt('.0');});assert.throws(SyntaxError,function(){BigInt('1e3');});"# = some true := by kernel_rfl

theorem syntax_signed : checked r#"assert.throws(SyntaxError,function(){BigInt('-0x5');});assert.throws(SyntaxError,function(){BigInt('+0B1');});assert.throws(SyntaxError,function(){BigInt('-0o7');});"# = some true := by kernel_rfl

theorem syntax_suffix : checked r#"assert.throws(SyntaxError,function(){BigInt('1n');});assert.throws(SyntaxError,function(){BigInt('0xfFn');});assert.throws(SyntaxError,function(){BigInt('010_100');});"# = some true := by kernel_rfl

theorem syntax_spaces : checked r#"assert.throws(SyntaxError,function(){BigInt('1 2');});assert.throws(SyntaxError,function(){BigInt('+ 2');});assert.throws(SyntaxError,function(){BigInt('\u0085');});"# = some true := by kernel_rfl

theorem syntax_zero : checked r#"assert.throws(SyntaxError,function(){BigInt('0B');});assert.throws(SyntaxError,function(){BigInt('-');});assert.throws(SyntaxError,function(){BigInt('0O8');});assert.throws(SyntaxError,function(){BigInt('0xG');});"# = some true := by kernel_rfl

theorem syntax_surrogate : checked r#"assert.throws(SyntaxError,function(){BigInt('\uD800');});assert.throws(SyntaxError,function(){BigInt('\uDFFF');});"# = some true := by kernel_rfl

theorem syntax_infinite : checked r#"assert.throws(SyntaxError,function(){BigInt('NaN');});assert.throws(SyntaxError,function(){BigInt('Infinity');});assert.throws(SyntaxError,function(){BigInt('-Infinity');});"# = some true := by kernel_rfl

theorem syntax_wrong : checked r#"assert.throws(RangeError,function(){BigInt('0x1.');});"# = some false := by kernel_rfl

theorem syntax_count : checked r#"assert.throws(TypeError,function(){BigInt('1_2');});"# = some false := by kernel_rfl

theorem syntax_leading : checked r#"assert.throws(SyntaxError,function(){BigInt('01');});"# = some false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Controls

#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_decimal
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_signed
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_suffix
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_spaces
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_zero
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_surrogate
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_infinite
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_wrong
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_count
#print axioms JsProof.Test262.BigIntConversion.Controls.syntax_leading

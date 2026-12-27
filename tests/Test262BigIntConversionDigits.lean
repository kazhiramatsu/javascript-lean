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

theorem digits_zero : checked r#"assert.sameValue(BigInt(''),0n);assert.sameValue(BigInt('  '),0n);assert.sameValue(BigInt('+0'),0n);assert.sameValue(BigInt('-0'),0n);"# = some true := by kernel_rfl

theorem digits_sign : checked r#"assert.sameValue(BigInt('-000099'),-99n);assert.sameValue(BigInt('+00123'),123n);"# = some true := by kernel_rfl

theorem digits_radix : checked r#"assert.sameValue(BigInt('0o101'),65n);assert.sameValue(BigInt('0XfF'),255n);assert.sameValue(BigInt('0B1001'),9n);"# = some true := by kernel_rfl

theorem digits_units : checked r#"assert.sameValue(BigInt('\t\n\u00A0+41\u3000\uFEFF'),41n);"# = some true := by kernel_rfl

theorem digits_line : checked r#"assert.sameValue(BigInt('\u2028-99\u2029'),-99n);assert.sameValue(BigInt('\v\f'),0n);"# = some true := by kernel_rfl

theorem digits_hidden : checked r#"assert.sameValue(BigInt('\u2000\u200a0B111\u202f'),7n);"# = some true := by kernel_rfl

theorem digits_large : checked r#"assert.sameValue(BigInt('184467440737095516161'),184467440737095516161n);"# = some true := by kernel_rfl

theorem digits_exact : checked r#"assert.sameValue(BigInt('12345678901234567890123456789012345678901234567890'),12345678901234567890123456789012345678901234567890n);"# = some true := by kernel_rfl

theorem digits_large_wrong : checked r#"assert.sameValue(BigInt('184467440737095516161'),184467440737095516160n);"# = some false := by kernel_rfl

theorem digits_leading_wrong : checked r#"assert.sameValue(BigInt('0123'),83n);"# = some false := by kernel_rfl

end JsProof.Test262.BigIntConversion.Controls

#print axioms JsProof.Test262.BigIntConversion.Controls.digits_zero
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_sign
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_radix
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_units
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_line
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_hidden
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_large
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_exact
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_large_wrong
#print axioms JsProof.Test262.BigIntConversion.Controls.digits_leading_wrong

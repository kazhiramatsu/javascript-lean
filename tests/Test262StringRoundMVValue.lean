import Test262StringRoundMV
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringRoundMV.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_carry : checked r#"assert.sameValue(String.prototype.trimEnd.call(100000000000000000321), '100000000000000000000');"# = some true := by kernel_rfl

theorem value_exponent : checked r#"assert.sameValue(String.prototype.trim.call(-42000000000000000000000), '-4.2e+22');"# = some true := by kernel_rfl

theorem value_point : checked r#"assert.sameValue(String.prototype.trimStart.call(800000000000000000000.095), '800000000000000000000', 'decimal');"# = some true := by kernel_rfl

theorem value_hex : checked r#"assert.sameValue(String.prototype.trim.call(0x20000000000001), '9007199254740992');"# = some true := by kernel_rfl

theorem value_signed_zero : checked r#"assert.sameValue(String.prototype.toWellFormed.call(-0), '0');"# = some true := by kernel_rfl

theorem value_check : checked r#"assert.sameValue(String.prototype.isWellFormed.call(1e-20), true);"# = some true := by kernel_rfl

end JsProof.Test262.StringRoundMV.Controls

#print axioms JsProof.Test262.StringRoundMV.Controls.value_carry
#print axioms JsProof.Test262.StringRoundMV.Controls.value_exponent
#print axioms JsProof.Test262.StringRoundMV.Controls.value_point
#print axioms JsProof.Test262.StringRoundMV.Controls.value_hex
#print axioms JsProof.Test262.StringRoundMV.Controls.value_signed_zero
#print axioms JsProof.Test262.StringRoundMV.Controls.value_check

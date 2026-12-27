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

theorem errors_exponent : checked r#"assert.sameValue(String.prototype.trim.call(2200000000000000000000), '2200000000000000000000');"# = some false := by kernel_rfl

theorem errors_sign : checked r#"assert.sameValue(String.prototype.trimEnd.call(-0), '-0');"# = some false := by kernel_rfl

theorem errors_point : checked r#"assert.sameValue(String.prototype.trim.call(-500000000000000000000.050), '-500000000000000000000.050');"# = some false := by kernel_rfl

theorem errors_type : checked r#"assert.sameValue(String.prototype.isWellFormed.call(2), 'true');"# = some false := by kernel_rfl

end JsProof.Test262.StringRoundMV.Controls

#print axioms JsProof.Test262.StringRoundMV.Controls.errors_exponent
#print axioms JsProof.Test262.StringRoundMV.Controls.errors_sign
#print axioms JsProof.Test262.StringRoundMV.Controls.errors_point
#print axioms JsProof.Test262.StringRoundMV.Controls.errors_type

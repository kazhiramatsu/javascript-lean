import Test262StringAnnexSubstr
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringAnnexSubstr.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_count : checked r#"assert.sameValue('petals'.substr(2,2),'ta');"# = some true := by kernel_rfl

theorem value_negative : checked r#"assert.sameValue('petals'.substr(-3.9,2),'al');"# = some true := by kernel_rfl

theorem value_coerced : checked r#"assert.sameValue('petals'.substr(true, '2'),'et');"# = some true := by kernel_rfl

theorem value_skipped : checked r#"assert.sameValue('petals'.substr(-2,undefined),'ls');"# = some true := by kernel_rfl

theorem value_clamp : checked r#"assert.sameValue('petals'.substr(-Infinity,Infinity),'petals');"# = some true := by kernel_rfl

theorem value_nan : checked r#"assert.sameValue('petals'.substr(NaN,NaN),'');"# = some true := by kernel_rfl

theorem value_ends : checked r#"assert.sameValue('petals'.substr(100,3),'');"# = some true := by kernel_rfl

theorem value_surrogate : checked r#"assert.sameValue('\ud83c\udf03'.substr(1,1),'\udf03');"# = some true := by kernel_rfl

theorem value_alias : checked r#"const method=String.prototype.substr;assert.sameValue(typeof method,'function');assert.sameValue(method.call(12045,1,2),'20');"# = some true := by kernel_rfl

end JsProof.Test262.StringAnnexSubstr.Controls

#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_count
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_negative
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_coerced
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_skipped
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_clamp
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_nan
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_ends
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_surrogate
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.value_alias

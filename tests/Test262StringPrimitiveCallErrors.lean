import Test262StringPrimitiveCall
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPrimitiveCall.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_nan : checked r#"if('lemon'.charAt(Number.NaN)!=='e'){throw new Test262Error('unit '+('lemon'.charAt(Number.NaN)));}"# = some false := by kernel_rfl

theorem errors_holes : checked r#"assert.sameValue('t22'.indexOf([2]),0);"# = some false := by kernel_rfl

theorem errors_comma : checked r#"assert.sameValue('apricot'.indexOf(['a','p']),0);"# = some false := by kernel_rfl

theorem errors_minus : checked r#"assert.sameValue('-0'.indexOf(-0),0);"# = some false := by kernel_rfl

theorem errors_actual : checked r#"if(''.charCodeAt(0)!==NaN){throw new Test262Error('comparison');}"# = some false := by kernel_rfl

end JsProof.Test262.StringPrimitiveCall.Controls

#print axioms JsProof.Test262.StringPrimitiveCall.Controls.errors_nan
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.errors_holes
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.errors_comma
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.errors_minus
#print axioms JsProof.Test262.StringPrimitiveCall.Controls.errors_actual

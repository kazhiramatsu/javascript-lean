import Test262StringIntrinsic
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIntrinsic.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem test_boolean : checked r#"assert.sameValue(isConstructor(String),true);new String(false);"# = some true := by kernel_rfl

theorem test_array : checked r#"assert.sameValue(isConstructor(String),true,'supported');new String(new Array(7,8));"# = some true := by kernel_rfl

theorem test_blank : checked r#"assert.sameValue(isConstructor(String),true);new String;"# = some true := by kernel_rfl

theorem test_failure : checked r#"assert.sameValue(isConstructor(String),false);new String('z');"# = some false := by kernel_rfl

end JsProof.Test262.StringIntrinsic.Controls

#print axioms JsProof.Test262.StringIntrinsic.Controls.test_boolean
#print axioms JsProof.Test262.StringIntrinsic.Controls.test_array
#print axioms JsProof.Test262.StringIntrinsic.Controls.test_blank
#print axioms JsProof.Test262.StringIntrinsic.Controls.test_failure

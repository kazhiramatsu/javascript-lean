import Test262RegExpProperties
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem loop_initial : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=3;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,3);"# = some true := by kernel_rfl

theorem loop_visibility : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),true);var z=8;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,8);"# = some false := by kernel_rfl

theorem loop_once : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=3;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,4);"# = some false := by kernel_rfl

theorem loop_wrong : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),false);assert.sameValue(RegExp.propertyIsEnumerable('prototype'),false);var z=3;for(var k in RegExp){if(k==='prototype'){z++;}}assert.sameValue(z,3);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpProperties.Controls

#print axioms JsProof.Test262.RegExpProperties.Controls.loop_initial
#print axioms JsProof.Test262.RegExpProperties.Controls.loop_visibility
#print axioms JsProof.Test262.RegExpProperties.Controls.loop_once
#print axioms JsProof.Test262.RegExpProperties.Controls.loop_wrong

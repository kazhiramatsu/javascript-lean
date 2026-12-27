import Test262StringCaseLegacy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCaseLegacy.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_primitive : checked r#"if('Arc'.toUpperCase() !== 'ARC'){throw new Test262Error('wrong');}"# = some true := by kernel_rfl

theorem direct_box : checked r#"if('ab'.toUpperCase() === new String('AB')){throw new Test262Error('boxed');}"# = some true := by kernel_rfl

theorem direct_immediate : checked r#"if(function(){return 'HELLO'}().toLowerCase() !== String('hello')){throw new Test262Error('bad');}"# = some true := by kernel_rfl

theorem direct_second : checked r#"if('É'.toLowerCase() !== 'é'){throw new Test262Error('1');}if('ß'.toUpperCase() !== 'SS'){throw new Test262Error('2');}"# = some true := by kernel_rfl

theorem direct_wrong_box : checked r#"if('ab'.toUpperCase() !== new String('AB')){throw new Test262Error('boxed');}"# = some false := by kernel_rfl

theorem direct_wrong_context : checked r#"if('Σ'.toLowerCase() !== 'ς'){throw new Test262Error('sigma');}"# = some false := by kernel_rfl

end JsProof.Test262.StringCaseLegacy.Controls

#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_primitive
#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_box
#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_immediate
#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_second
#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_wrong_box
#print axioms JsProof.Test262.StringCaseLegacy.Controls.direct_wrong_context

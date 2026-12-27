import Test262StringTrimBox
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringTrimBox.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_plain : checked r#"var subject=String(' x ');assert.sameValue(subject.trim(),'x','call');assert.sameValue(subject.toString(),' x ');"# = some true := by kernel_rfl

theorem value_object : checked r#"var subject=new String('\tQ');assert.sameValue(subject.trim(),'Q','call');assert.sameValue(subject.toString(),'\tQ');"# = some true := by kernel_rfl

theorem value_zeroarg : checked r#"assert.sameValue(String.prototype.trim.call(new String), '');"# = some true := by kernel_rfl

theorem value_null : checked r#"var subject=new String(null);assert.sameValue(subject.trim(),'null','call');"# = some true := by kernel_rfl

theorem value_void : checked r#"var subject=new String(undefined);assert.sameValue(subject.trim(),'undefined','call');"# = some true := by kernel_rfl

end JsProof.Test262.StringTrimBox.Controls

#print axioms JsProof.Test262.StringTrimBox.Controls.value_plain
#print axioms JsProof.Test262.StringTrimBox.Controls.value_object
#print axioms JsProof.Test262.StringTrimBox.Controls.value_zeroarg
#print axioms JsProof.Test262.StringTrimBox.Controls.value_null
#print axioms JsProof.Test262.StringTrimBox.Controls.value_void

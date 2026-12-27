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

theorem bad_object : checked r#"var subject=new String(' y');assert.sameValue(subject.trim(),' y','call');"# = some false := by kernel_rfl

theorem bad_original : checked r#"var subject=String('q ');assert.sameValue(subject.trim(),'q','call');assert.sameValue(subject.toString(),'q');"# = some false := by kernel_rfl

theorem bad_default : checked r#"assert.sameValue(String.prototype.trim.call(new String()),'undefined');"# = some false := by kernel_rfl

end JsProof.Test262.StringTrimBox.Controls

#print axioms JsProof.Test262.StringTrimBox.Controls.bad_object
#print axioms JsProof.Test262.StringTrimBox.Controls.bad_original
#print axioms JsProof.Test262.StringTrimBox.Controls.bad_default

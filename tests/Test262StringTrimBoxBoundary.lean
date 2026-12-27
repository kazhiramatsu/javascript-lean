import Test262StringTrimBox
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringTrimBox.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unknown : accepted "var subject=String('a');assert.sameValue(changed.trim(),'a','call');" = false := by kernel_rfl

theorem excluded_removed : accepted "var subject=String('');assert.sameValue(subject.trimEnd(),'','call');" = false := by kernel_rfl

theorem excluded_nested : accepted "var subject=String(eval());assert.sameValue(subject.trim(),'undefined','call');" = false := by kernel_rfl

theorem excluded_changed : accepted "var subject=new String('A');subject.trim=undefined;assert.sameValue(subject.trim(),'A','call');" = false := by kernel_rfl

theorem excluded_ignored : accepted "var subject=String('a');assert.sameValue(subject.trim(),'a','call');void 42;" = false := by kernel_rfl

end JsProof.Test262.StringTrimBox.Boundary

#print axioms JsProof.Test262.StringTrimBox.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringTrimBox.Boundary.excluded_removed
#print axioms JsProof.Test262.StringTrimBox.Boundary.excluded_nested
#print axioms JsProof.Test262.StringTrimBox.Boundary.excluded_changed
#print axioms JsProof.Test262.StringTrimBox.Boundary.excluded_ignored

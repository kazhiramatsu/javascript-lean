import Test262StringCasePoint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCasePoint.Wrong

private def checked (s : String) : Option Bool := (parse s).map Test.check

theorem wrong_upper : checked r#"assert.sameValue(String.fromCodePoint(0x73).toUpperCase().codePointAt(0), 0x73);"# = some false := by kernel_rfl
theorem wrong_pair : checked r#"assert.sameValue(String.fromCodePoint(0x1040f).toLowerCase().codePointAt(0), 0x1040f);"# = some false := by kernel_rfl
theorem wrong_sigma : checked r#"assert.sameValue(String.fromCodePoint(0x3a3).toLowerCase().codePointAt(0), 0x3c2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCasePoint.Wrong.wrong_upper
#print axioms JsProof.Test262.StringCasePoint.Wrong.wrong_pair
#print axioms JsProof.Test262.StringCasePoint.Wrong.wrong_sigma

end JsProof.Test262.StringCasePoint.Wrong

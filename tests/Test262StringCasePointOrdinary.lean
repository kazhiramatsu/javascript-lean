import Test262StringCasePoint
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCasePoint.Ordinary

private def checked (s : String) : Option Bool := (parse s).map Test.check

theorem basic : checked r#"assert.sameValue(String.fromCodePoint(0x63).toUpperCase().codePointAt(0), 0x43);"# = some true := by kernel_rfl
theorem pair : checked r#"assert.sameValue(String.fromCodePoint(0x10425).toLowerCase().codePointAt(0), 0x1044d); // astral"# = some true := by kernel_rfl
theorem greek : checked r#"assert.sameValue(String.fromCodePoint(0x3a3).toLowerCase().codePointAt(0), 0x3c3);"# = some true := by kernel_rfl
theorem single : checked r#"assert.sameValue(String.fromCodePoint(0xd800).toUpperCase().codePointAt(0), 0xd800);"# = some true := by kernel_rfl
theorem zero : checked r#"assert.sameValue(String.fromCodePoint(0x0).toUpperCase().codePointAt(0), 0x0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCasePoint.Ordinary.basic
#print axioms JsProof.Test262.StringCasePoint.Ordinary.pair
#print axioms JsProof.Test262.StringCasePoint.Ordinary.greek
#print axioms JsProof.Test262.StringCasePoint.Ordinary.single
#print axioms JsProof.Test262.StringCasePoint.Ordinary.zero

end JsProof.Test262.StringCasePoint.Ordinary

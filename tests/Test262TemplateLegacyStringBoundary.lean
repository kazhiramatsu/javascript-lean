import Test262TemplateLegacyString
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TemplateLegacyString.Boundary

private def admitted (s : String) : Bool := ((TemplateLegacyString.read s).map TemplateLegacyString.check).getD false

theorem excluded_bare_zero : admitted r#"assert.sameValue(`${'\0'}`, '\u0000');"# = false := by kernel_rfl
theorem excluded_direct : admitted r#"assert.sameValue(`\031`, '\u0019');"# = false := by kernel_rfl
theorem excluded_invalid : admitted r#"assert.sameValue(`\07${'\123'}`, 'S');"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"assert.sameValue(`${'\'}`, '');"# = false := by kernel_rfl
theorem excluded_tag : admitted r#"assert.sameValue(tag`${'\031'}`, '\u0019');"# = false := by kernel_rfl
theorem excluded_strict : admitted r#""use strict";assert.sameValue(`${'\031'}`, '\u0019');"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(`${'\031'}`, '\u0019');next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_bare_zero
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_direct
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_invalid
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_empty
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_tag
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_strict
#print axioms JsProof.Test262.TemplateLegacyString.Boundary.excluded_extra

end JsProof.Test262.TemplateLegacyString.Boundary

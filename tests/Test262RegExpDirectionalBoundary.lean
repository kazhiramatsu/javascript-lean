import Test262RegExpDirectional
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectional.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpDirectional.lexAll s | return false
  return (RegExpDirectional.parse ts).isSome

theorem excluded_invalid_name : admitted r#"assert.sameValue("ab".match(/(?<Z)x/),null);"# = false := by kernel_rfl
theorem excluded_undeclared_reference : admitted r#"assert.sameValue("ab".match(/(?<=(a)\2)x/),null);"# = false := by kernel_rfl
theorem excluded_increasing_only : admitted r#"assert.sameValue("ab".match(/(?<=[r-d])x/),null);"# = false := by kernel_rfl
theorem excluded_quantified_assertion : admitted r#"assert.sameValue("ab".match(/(?<=a)?x/),null);"# = false := by kernel_rfl
theorem excluded_descending_count : admitted r#"assert.sameValue("ab".match(/(?<=(a){3,2})x/),null);"# = false := by kernel_rfl
theorem excluded_invalid_flag : admitted r#"assert.sameValue("ab".match(/(?<=a)x/ii),null);"# = false := by kernel_rfl
theorem excluded_unicode_mode : admitted r#"assert.sameValue("ab".match(/(?<=a)x/u),null);"# = false := by kernel_rfl
theorem excluded_expression : admitted r#"assert.sameValue(("ab"+"c").match(/(?<=a)x/),null);"# = false := by kernel_rfl
theorem excluded_array_hole : admitted r#"assert.compareArray("ab".match(/(?<=(a))b/),["b",,"a"]);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue("ab".match(/(?<=a)x/),null); run();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_invalid_name
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_undeclared_reference
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_increasing_only
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_quantified_assertion
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_descending_count
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_invalid_flag
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_unicode_mode
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_array_hole
#print axioms JsProof.Test262.RegExpDirectional.Boundary.excluded_suffix

end JsProof.Test262.RegExpDirectional.Boundary

import Test262StringSearchUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSearchUnits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSearchUnits.lexAll s | return false
  return (StringSearchUnits.parse ts).isSome

theorem excluded_line_separator : admitted r#"// a assert.sameValue("z".indexOf("z"),0);"# = false := by kernel_rfl
theorem excluded_paragraph : admitted r#"/* */assert.sameValue("z".indexOf("z"),0);"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"assert.sameValue("z".indexOf("z"),0);missing();"# = false := by kernel_rfl
theorem excluded_other_method : admitted r#"assert.sameValue("z".normalize(),"z");"# = false := by kernel_rfl
theorem excluded_unclosed : admitted r#"assert.sameValue("x".indexOf('q),2);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSearchUnits.Boundary.excluded_line_separator
#print axioms JsProof.Test262.StringSearchUnits.Boundary.excluded_paragraph
#print axioms JsProof.Test262.StringSearchUnits.Boundary.excluded_dangling
#print axioms JsProof.Test262.StringSearchUnits.Boundary.excluded_other_method
#print axioms JsProof.Test262.StringSearchUnits.Boundary.excluded_unclosed

end JsProof.Test262.StringSearchUnits.Boundary

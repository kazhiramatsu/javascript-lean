import Test262StringSpaceTrim
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpaceTrim.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSpaceTrim.lexAll s | return false
  return (StringSpaceTrim.parse ts).isSome

theorem excluded_callee : admitted r#"var gap=String.fromCodePoint(10);assert.sameValue(gap.trim(),"");"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"var gap=String.fromCharCode(10);assert.sameValue(gap.trim(1),"");"# = false := by kernel_rfl
theorem excluded_unread : admitted r#"var gap=String.fromCharCode(10);assert.sameValue(other.trim(),"");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var String=String.fromCharCode(10);assert.sameValue(String.trim(),"");"# = false := by kernel_rfl
theorem excluded_irrelevant : admitted r#"var gap=String.fromCharCode(10);assert.sameValue(('a').trim(),"");"# = false := by kernel_rfl
theorem excluded_bad_unit : admitted r#"var gap=String.fromCharCode(-1);assert.sameValue(gap.trim(),"");"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var gap=String.fromCharCode(10);assert.sameValue(gap.trim(),"");gap='';"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_callee
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_flags
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_unread
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_alias
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_irrelevant
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_bad_unit
#print axioms JsProof.Test262.StringSpaceTrim.Boundary.excluded_tail

end JsProof.Test262.StringSpaceTrim.Boundary

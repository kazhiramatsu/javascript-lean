import Test262AnnexDynamicComment
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDynamicComment.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDynamicComment.lexAll s | return false
  return (AnnexDynamicComment.parse ts).isSome

theorem excluded_payload : admitted r#"Function("\n-->\nthrow 0");"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"Function("<!--\nreturn 3");"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"Function("x", "<!--");"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"Function(obj.toString());"# = false := by kernel_rfl
theorem excluded_more : admitted r#"Function("", "", "");"# = false := by kernel_rfl
theorem excluded_later : admitted r#"Function(""); x();"# = false := by kernel_rfl
theorem excluded_comment : admitted r#"Function("/*", "*/");"# = false := by kernel_rfl
theorem excluded_wrong_type : admitted r#"assert.throws(TypeError, () => Function("-->",""));"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assert.throws(SyntaxError, ()
=> Function("-->",""));"# = false := by kernel_rfl
theorem excluded_space_arrow : admitted r#"assert.throws(SyntaxError, () = > Function("-->",""));"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_payload
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_suffix
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_parameter
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_getter
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_more
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_later
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_comment
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_wrong_type
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_restricted
#print axioms JsProof.Test262.AnnexDynamicComment.Boundary.excluded_space_arrow

end JsProof.Test262.AnnexDynamicComment.Boundary

import Test262StringAdvanceIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringAdvanceIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringAdvanceIndex.lexAll s | return false
  return (StringAdvanceIndex.parse ts).isSome

theorem excluded_missing_unicode : admitted r#"assert.compareArray("Y".match(/Y|/g), ["Y", ""]);"# = false := by kernel_rfl
theorem excluded_duplicate_flags : admitted r#"assert.compareArray("Y".match(/Y|/ugu), ["Y", ""]);"# = false := by kernel_rfl
theorem excluded_raw_class : admitted r#"assert.compareArray("Y".match(/[Y|/gu), ["Y", ""]);"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert.compareArray("Y"["split"](/Z|/u), ["Y"]);"# = false := by kernel_rfl
theorem excluded_bare_string : admitted r#"assert.sameValue("Q".replace("Q", "*"), "*");"# = false := by kernel_rfl
theorem excluded_extra_limit : admitted r#"assert.compareArray("Z".split(/Q/u, 0), []);"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"assert.sameValue("X".replace(/X|/gu, () => "*"), "**");"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.compareArray("Z".match(/X|/gu), ["", ""]); external();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_missing_unicode
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_duplicate_flags
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_raw_class
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_computed
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_bare_string
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_extra_limit
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_callback
#print axioms JsProof.Test262.StringAdvanceIndex.Boundary.excluded_trailing

end JsProof.Test262.StringAdvanceIndex.Boundary

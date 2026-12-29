import Test262JSONReviver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReviver.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONReviver.lexAll s | return false
  return (JSONReviver.parse ts).isSome

theorem excluded_shadowed : admitted r#"var seen = []; function JSON(name, val) { seen.push(name); return val; } JSON.parse('false', JSON); assert.compareArray(seen, [""]);"# = false := by kernel_rfl
theorem excluded_line_after_return : admitted r#"var seen = []; function visit(name, val) { seen.push(name); return
val; } JSON.parse('null', visit); assert.compareArray(seen, [""]);"# = false := by kernel_rfl
theorem excluded_line_in_comment : admitted r#"assert.throws(Test262Error, function(){ JSON.parse('null', function(){ throw/*
*/new Test262Error(); }); });"# = false := by kernel_rfl
theorem excluded_wrong_this : admitted r#"var seen = []; function visit(name, val) { this.push(name); return val; } JSON.parse('[]', visit); assert.compareArray(seen, [""]);"# = false := by kernel_rfl
theorem excluded_context : admitted r#"var seen = []; function visit(name, val, context) { seen.push(name); return val; } JSON.parse('true', visit); assert.compareArray(seen, [""]);"# = false := by kernel_rfl
theorem excluded_same_binding : admitted r#"var seen = []; function visit(seen, val) { seen.push(seen); return val; } JSON.parse('{}', visit); assert.compareArray(seen, [""]);"# = false := by kernel_rfl
theorem excluded_other_throw : admitted r#"assert.throws(Test262Error, function(){ JSON.parse('true', function(){ throw new TypeError(); }); });"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_shadowed
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_line_after_return
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_line_in_comment
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_wrong_this
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_context
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_same_binding
#print axioms JsProof.Test262.JSONReviver.Boundary.excluded_other_throw

end JsProof.Test262.JSONReviver.Boundary

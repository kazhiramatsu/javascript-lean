import Test262JSONControlLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONControlLoop.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONControlLoop.lexAll s | return false
  return (JSONControlLoop.parse ts).isSome

theorem excluded_hole : admitted r#"var values = new Array(); values[0] = "?"; values[3] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var values = new Array(); values[0] = "?"; values[0] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_different_subject : admitted r#"var values = new Array(); values[0] = "?"; values[1] = "!"; for (var k in replacement) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_key_alias : admitted r#"var values = new Array(); values[0] = "?"; values[1] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ var k = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_source_alias : admitted r#"var values = new Array(); values[0] = "?"; values[1] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ var values = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_intrinsic_alias : admitted r#"var values = new Array(); values[0] = "?"; values[1] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ var JSON = JSON.parse(values[k]); }); }"# = false := by kernel_rfl
theorem excluded_extra_effect : admitted r#"var values = new Array(); values[0] = "?"; values[1] = "!"; for (var k in values) { assert.throws(SyntaxError, function(){ values[k] = ''; var result = JSON.parse(values[k]); }); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_hole
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_duplicate
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_different_subject
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_key_alias
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_source_alias
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_intrinsic_alias
#print axioms JsProof.Test262.JSONControlLoop.Boundary.excluded_extra_effect

end JsProof.Test262.JSONControlLoop.Boundary

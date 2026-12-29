import Test262JSONControlLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONControlLoop.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONControlLoop.lexAll s | none
  let c ← JSONControlLoop.parse ts
  return JSONControlLoop.check c

theorem late_valid : checked r#"var values = new Array(); values[0] = "?"; values[1] = ".."; values[2] = "3"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = some false := by kernel_rfl
theorem number_list : checked r#"var values = new Array(); values[0] = "1"; values[1] = "2"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse('[' + values[k] + ']'); }); }"# = some false := by kernel_rfl
theorem escaped_unit : checked r#"var values = new Array(); values[0] = "\"\\u0000\""; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = some false := by kernel_rfl
theorem valid_name : checked r#"var values = new Array(); values[0] = "\"a\""; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse('{' + values[k] + ':true}'); }); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONControlLoop.Wrong.late_valid
#print axioms JsProof.Test262.JSONControlLoop.Wrong.number_list
#print axioms JsProof.Test262.JSONControlLoop.Wrong.escaped_unit
#print axioms JsProof.Test262.JSONControlLoop.Wrong.valid_name

end JsProof.Test262.JSONControlLoop.Wrong

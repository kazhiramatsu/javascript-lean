import Test262JSONControlLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONControlLoop.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONControlLoop.lexAll s | none
  let c ← JSONControlLoop.parse ts
  return JSONControlLoop.check c

theorem several_strings : checked r#"var values = new Array(); values[0] = "\"a\u0000\""; values[1] = "\"\\q\""; values[2] = "\"}"; values[3] = "\"b\n\""; values[4] = "\"\u001f\""; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse('[' + values[k] + ']'); }); }"# = some true := by kernel_rfl
theorem bad_key : checked r#"var values = new Array(); values[0] = "01"; values[1] = "u"; values[2] = "-2"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse('{' + values[k] + ':5}'); }); }"# = some true := by kernel_rfl
theorem missing_value : checked r#"var values = new Array(); values[0] = ","; values[1] = "  "; values[2] = ":"; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse(values[k]); }); }"# = some true := by kernel_rfl
theorem uses_twice : checked r#"var values = new Array(); values[0] = "?"; values[1] = "."; for (var k in values) { assert.throws(SyntaxError, function(){ var result = JSON.parse('[' + values[k] + ',' + values[k] + ']'); }); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONControlLoop.Ordinary.several_strings
#print axioms JsProof.Test262.JSONControlLoop.Ordinary.bad_key
#print axioms JsProof.Test262.JSONControlLoop.Ordinary.missing_value
#print axioms JsProof.Test262.JSONControlLoop.Ordinary.uses_twice

end JsProof.Test262.JSONControlLoop.Ordinary

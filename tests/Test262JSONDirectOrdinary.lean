import Test262JSONDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONDirect.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONDirect.lexAll s | none
  let c ← JSONDirect.parse ts
  return JSONDirect.check c

theorem bad_member : checked r#"assert.throws(SyntaxError,function(){JSON.parse('{"a":[0,]}');});"# = some true := by kernel_rfl
theorem nested : checked r#"JSON.parse('{"x":[true,' + 'null,2]}');"# = some true := by kernel_rfl
theorem unicode_unit : checked r#"assert.sameValue(JSON.parse('"\\uD812"'),'\uD812');"# = some true := by kernel_rfl
theorem signed_input : checked r#"assert.sameValue(JSON.parse(-0),0); assert.sameValue(JSON.parse('-0'),-0);"# = some true := by kernel_rfl
theorem exponent : checked r#"assert.sameValue(JSON.parse('-2.5e+2'),-250);"# = some true := by kernel_rfl
theorem non_json_ws : checked r#"assert.throws(SyntaxError,function(){JSON.parse('\u00a0false')});"# = some true := by kernel_rfl
theorem symbol_coercion : checked r#"var localKey = Symbol('k'); assert.throws(TypeError,function(){JSON.parse(localKey);});"# = some true := by kernel_rfl
theorem leading_zero : checked r#"assert.throws(SyntaxError,function(){JSON.parse('01');});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONDirect.Ordinary.bad_member
#print axioms JsProof.Test262.JSONDirect.Ordinary.nested
#print axioms JsProof.Test262.JSONDirect.Ordinary.unicode_unit
#print axioms JsProof.Test262.JSONDirect.Ordinary.signed_input
#print axioms JsProof.Test262.JSONDirect.Ordinary.exponent
#print axioms JsProof.Test262.JSONDirect.Ordinary.non_json_ws
#print axioms JsProof.Test262.JSONDirect.Ordinary.symbol_coercion
#print axioms JsProof.Test262.JSONDirect.Ordinary.leading_zero

end JsProof.Test262.JSONDirect.Ordinary

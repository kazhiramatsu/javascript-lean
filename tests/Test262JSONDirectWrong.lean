import Test262JSONDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONDirect.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONDirect.lexAll s | none
  let c ← JSONDirect.parse ts
  return JSONDirect.check c

theorem missed_zero : checked r#"assert.sameValue(JSON.parse('-0e0'),0);"# = some false := by kernel_rfl
theorem array_accepted : checked r#"assert.throws(SyntaxError,function(){JSON.parse('[1,2]');});"# = some false := by kernel_rfl
theorem wrong_kind : checked r#"assert.throws(TypeError,function(){JSON.parse('"bad');});"# = some false := by kernel_rfl
theorem wrong_text : checked r#"assert.sameValue(JSON.parse('"\\n"'),'n');"# = some false := by kernel_rfl
theorem symbol_misread : checked r#"var s = Symbol('s'); assert.throws(SyntaxError,function(){JSON.parse(s);});"# = some false := by kernel_rfl
theorem coerced_text : checked r#"assert.sameValue(JSON.parse('true'),'true');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONDirect.Wrong.missed_zero
#print axioms JsProof.Test262.JSONDirect.Wrong.array_accepted
#print axioms JsProof.Test262.JSONDirect.Wrong.wrong_kind
#print axioms JsProof.Test262.JSONDirect.Wrong.wrong_text
#print axioms JsProof.Test262.JSONDirect.Wrong.symbol_misread
#print axioms JsProof.Test262.JSONDirect.Wrong.coerced_text

end JsProof.Test262.JSONDirect.Wrong

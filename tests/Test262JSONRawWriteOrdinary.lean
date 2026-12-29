import Test262JSONRawWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawWrite.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawWrite.lexAll s | none
  let c ← JSONRawWrite.parse ts
  return JSONRawWrite.check c

theorem records : checked r#"assert.sameValue(JSON.stringify([{n:JSON.rawJSON('3.00'),4:JSON.rawJSON(false)}]),"[{\"4\":false,\"n\":3.00}]");assert.sameValue(JSON.stringify(JSON.rawJSON(1.25e1)),"12.5");assert.sameValue(JSON.stringify(JSON.rawJSON(-0)),"0");"# = some true := by kernel_rfl
theorem escaped : checked r#"assert.sameValue(JSON.stringify(JSON.rawJSON('"a\\tb"')),"\"a\\tb\"");"# = some true := by kernel_rfl
theorem exact_big : checked r#"assert.sameValue(JSON.stringify({1e2:JSON.rawJSON(9007199254740993n)}),"{\"100\":9007199254740993}");"# = some true := by kernel_rfl
theorem ordinary : checked r#"assert.sameValue(JSON.stringify({rawJSON:JSON.rawJSON(-28)}),"{\"rawJSON\":-28}");"# = some true := by kernel_rfl
theorem dense : checked r#"assert.sameValue(JSON.stringify({a:[[JSON.rawJSON(null)],[],{}]}),"{\"a\":[[null],[],{}]}");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONRawWrite.Ordinary.records
#print axioms JsProof.Test262.JSONRawWrite.Ordinary.escaped
#print axioms JsProof.Test262.JSONRawWrite.Ordinary.exact_big
#print axioms JsProof.Test262.JSONRawWrite.Ordinary.ordinary
#print axioms JsProof.Test262.JSONRawWrite.Ordinary.dense

end JsProof.Test262.JSONRawWrite.Ordinary

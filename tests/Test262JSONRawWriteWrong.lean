import Test262JSONRawWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawWrite.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONRawWrite.lexAll s | none
  let c ← JSONRawWrite.parse ts
  return JSONRawWrite.check c

theorem quoted : checked r#"assert.sameValue(JSON.stringify(JSON.rawJSON('false')),"\"false\"");"# = some false := by kernel_rfl
theorem rounded : checked r#"assert.sameValue(JSON.stringify(JSON.rawJSON('3.00')),"3");"# = some false := by kernel_rfl
theorem swapped : checked r#"assert.sameValue(JSON.stringify([JSON.rawJSON(1),JSON.rawJSON(0)]),"[0,1]");"# = some false := by kernel_rfl
theorem forged : checked r#"assert.sameValue(JSON.stringify({rawJSON:JSON.rawJSON(12)}),"12");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawWrite.Wrong.quoted
#print axioms JsProof.Test262.JSONRawWrite.Wrong.rounded
#print axioms JsProof.Test262.JSONRawWrite.Wrong.swapped
#print axioms JsProof.Test262.JSONRawWrite.Wrong.forged

end JsProof.Test262.JSONRawWrite.Wrong

import Test262JSONStringify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringify.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringify.lexAll s | none
  let c ← JSONStringify.parse ts
  return JSONStringify.check c

theorem duplicate : checked r#"assert.sameValue(JSON.stringify({a:true},['a','a']),'{"a":true,"a":true}');"# = some false := by kernel_rfl
theorem missing : checked r#"assert.sameValue(JSON.stringify([undefined]),'[]');"# = some false := by kernel_rfl
theorem minus_zero : checked r#"assert.sameValue(JSON.stringify({v:-0}),'{"v":-0}');"# = some false := by kernel_rfl
theorem non_throw : checked r#"assert.throws(TypeError,()=>JSON.stringify(Object('2')));"# = some false := by kernel_rfl
theorem wrong_width : checked r#"assert.sameValue(JSON.stringify([false],null,11),JSON.stringify([false],null,9));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringify.Wrong.duplicate
#print axioms JsProof.Test262.JSONStringify.Wrong.missing
#print axioms JsProof.Test262.JSONStringify.Wrong.minus_zero
#print axioms JsProof.Test262.JSONStringify.Wrong.non_throw
#print axioms JsProof.Test262.JSONStringify.Wrong.wrong_width

end JsProof.Test262.JSONStringify.Wrong

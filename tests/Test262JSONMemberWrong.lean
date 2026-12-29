import Test262JSONMember
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONMember.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONMember.lexAll s | none
  let c ← JSONMember.parse ts
  return JSONMember.check c

theorem stale_value : checked r#"var record=JSON.parse('{"k":"start","k":"end"}');assert.sameValue(record.k,'start');"# = some false := by kernel_rfl
theorem plain_length : checked r#"var data=JSON.parse('{"value":{"length":0}}');assert(Array.isArray(data.value));"# = some false := by kernel_rfl
theorem wrong_root : checked r#"var outer=JSON.parse('[0]');assert.sameValue(Object.getPrototypeOf(outer),Object.prototype);"# = some false := by kernel_rfl
theorem wrong_zero : checked r#"var empty=JSON.parse('{"size":-0}');assert.sameValue(empty.size,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONMember.Wrong.stale_value
#print axioms JsProof.Test262.JSONMember.Wrong.plain_length
#print axioms JsProof.Test262.JSONMember.Wrong.wrong_root
#print axioms JsProof.Test262.JSONMember.Wrong.wrong_zero

end JsProof.Test262.JSONMember.Wrong

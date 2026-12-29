import Test262JSONMember
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONMember.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONMember.lexAll s | none
  let c ← JSONMember.parse ts
  return JSONMember.check c

theorem data_alias : checked r#"var pair=JSON.parse('{"__proto__":[true],"k":4}'); assert(Array.isArray(pair["__proto__"])); assert.sameValue(Object.getPrototypeOf(pair), Object.prototype);"# = some true := by kernel_rfl
theorem last_text : checked r#"var entry=JSON.parse('{"label":false,"label":"end"}');assert.sameValue(entry.label,"end");"# = some true := by kernel_rfl
theorem nested : checked r#"var list=JSON.parse('[[1],null]');assert(Array.isArray(list[0]));assert.sameValue(list[1],null);"# = some true := by kernel_rfl
theorem not_getter : checked r#"var data=JSON.parse('{"constructor":-0}');assert.sameValue(data.constructor,-0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONMember.Ordinary.data_alias
#print axioms JsProof.Test262.JSONMember.Ordinary.last_text
#print axioms JsProof.Test262.JSONMember.Ordinary.nested
#print axioms JsProof.Test262.JSONMember.Ordinary.not_getter

end JsProof.Test262.JSONMember.Ordinary

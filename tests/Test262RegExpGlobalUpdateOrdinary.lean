import Test262RegExpGlobalUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGlobalUpdate.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGlobalUpdate.lexAll s | none
  let c ← RegExpGlobalUpdate.parse ts
  return RegExpGlobalUpdate.check c

theorem outside : checked r#"var text = 'b'; var query = /b/g; query.lastIndex = 5; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = some true := by kernel_rfl
theorem repeated : checked r#"var text = 'aαa'; var query = /a/g; query.lastIndex = 2; var list = text.match(query); assert.sameValue(list.length, 2); list.forEach(function(entry) { assert.sameValue(entry, 'a'); }); assert.sameValue(query.lastIndex, 0);"# = some true := by kernel_rfl
theorem shadow_formal : checked r#"var text = 'z'; var query = /z/g; query.lastIndex = 0; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(list) { assert.sameValue(list, 'z'); }); assert.sameValue(query.lastIndex, 0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpGlobalUpdate.Ordinary.outside
#print axioms JsProof.Test262.RegExpGlobalUpdate.Ordinary.repeated
#print axioms JsProof.Test262.RegExpGlobalUpdate.Ordinary.shadow_formal

end JsProof.Test262.RegExpGlobalUpdate.Ordinary

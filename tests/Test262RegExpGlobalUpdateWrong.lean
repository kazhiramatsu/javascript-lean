import Test262RegExpGlobalUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGlobalUpdate.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGlobalUpdate.lexAll s | none
  let c ← RegExpGlobalUpdate.parse ts
  return RegExpGlobalUpdate.check c

theorem visited : checked r#"var text = 'b'; var query = /b/g; query.lastIndex = 2; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'x'); }); assert.sameValue(query.lastIndex, 0);"# = some false := by kernel_rfl
theorem stale : checked r#"var text = 'b'; var query = /b/g; query.lastIndex = 2; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 2);"# = some false := by kernel_rfl
theorem wrong_size : checked r#"var text = 'b'; var query = /b/g; query.lastIndex = 2; var list = text.match(query); assert.sameValue(list.length, 2); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGlobalUpdate.Wrong.visited
#print axioms JsProof.Test262.RegExpGlobalUpdate.Wrong.stale
#print axioms JsProof.Test262.RegExpGlobalUpdate.Wrong.wrong_size

end JsProof.Test262.RegExpGlobalUpdate.Wrong

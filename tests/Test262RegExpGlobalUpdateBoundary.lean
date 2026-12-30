import Test262RegExpGlobalUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGlobalUpdate.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpGlobalUpdate.lexAll s | return false
  return (RegExpGlobalUpdate.parse ts).isSome

theorem excluded_shadow : admitted r#"var text = 'b'; var query = /b/g; query.lastIndex = 0; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(assert) { assert.sameValue(assert, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_typo : admitted r#"var text = 'b'; var query = /b/g; query.lastIndex = 5; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(other, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var text = 'b'; var query = /b/g; query.lastIndex = 5; var list = query.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_assign : admitted r#"var text = 'b'; var query = /b/g; list.lastIndex = 5; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_missing_flag : admitted r#"var text = 'b'; var query = /b/; query.lastIndex = 5; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"var text = 'b'; var query = /b/g; query.lastIndex = 5; var list = text.match(query); assert.sameValue(list.length, 1); list.forEach(function(entry) { query.lastIndex = 3; assert.sameValue(entry, 'b'); }); assert.sameValue(query.lastIndex, 0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_typo
#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_foreign
#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_assign
#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_missing_flag
#print axioms JsProof.Test262.RegExpGlobalUpdate.Boundary.excluded_changed

end JsProof.Test262.RegExpGlobalUpdate.Boundary

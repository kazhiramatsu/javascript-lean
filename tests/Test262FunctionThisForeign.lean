import Test262FunctionThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionThis.Foreign

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionThis.lexAll s | none
  let c ← FunctionThis.parse ts
  return FunctionThis.check true c

theorem callee_global : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; assert.sameValue(see(), realm); assert.sameValue(see.call(null),realm);"# = some true := by kernel_rfl
theorem new_box : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call(false); assert.sameValue(current.constructor, realm.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = some true := by kernel_rfl
theorem fresh_reference : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call({}); assert.sameValue(current.constructor, Object); assert(current instanceof Object); "# = some true := by kernel_rfl
theorem caller_global : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; assert.sameValue(see.call(undefined), this);"# = some false := by kernel_rfl
theorem bad_class : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call(5); assert.sameValue(current.constructor, Number); assert(current instanceof Number); "# = some false := by kernel_rfl
theorem foreign_object : checked r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call({}); assert.sameValue(current.constructor, Object); assert(current instanceof realm.Object); "# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionThis.Foreign.callee_global
#print axioms JsProof.Test262.FunctionThis.Foreign.new_box
#print axioms JsProof.Test262.FunctionThis.Foreign.fresh_reference
#print axioms JsProof.Test262.FunctionThis.Foreign.caller_global
#print axioms JsProof.Test262.FunctionThis.Foreign.bad_class
#print axioms JsProof.Test262.FunctionThis.Foreign.foreign_object

end JsProof.Test262.FunctionThis.Foreign

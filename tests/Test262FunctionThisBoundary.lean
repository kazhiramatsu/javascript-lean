import Test262FunctionThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionThis.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionThis.lexAll s | return false
  return (FunctionThis.parse ts).isSome

theorem excluded_line_break : admitted r#"function probe(){ return
(this instanceof Boolean); } assert.sameValue(probe.call(true), false);"# = false := by kernel_rfl
theorem excluded_unsupported_list : admitted r#"function probe(){ return (this instanceof Number); } assert.sameValue(probe.apply(-6, []), false);"# = false := by kernel_rfl
theorem excluded_constructor_shadow : admitted r#"function Boolean(){ return (this instanceof Boolean); } assert.sameValue(Boolean.call(true), false);"# = false := by kernel_rfl
theorem excluded_other_callee : admitted r#"function probe(){ return (this instanceof Boolean); } assert.sameValue(unknown.call(true), false);"# = false := by kernel_rfl
theorem excluded_class_shadow : admitted r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var realm; realm = see.call(false); assert.sameValue(realm.constructor, realm.Boolean); assert(realm instanceof realm.Boolean); realm = see.call(9); assert.sameValue(realm.constructor, realm.Number); assert(realm instanceof realm.Number); realm = see.call("x"); assert.sameValue(realm.constructor, realm.String); assert(realm instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_unknown_subject : admitted r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call(false); assert.sameValue(other.constructor, realm.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_constructor_name : admitted r#"var realm = $262.createRealm().global; var see = new realm.Function("return this;"); var current; current = see.call(false); assert.sameValue(current.constructor, remote.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_local_function : admitted r#"var realm = $262.createRealm().global; var see = new Function("return this;"); var current; current = see.call(false); assert.sameValue(current.constructor, realm.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_indirect_code : admitted r#"var realm = $262.createRealm().global; var see = new realm.Function("return (this,1);"); var current; current = see.call(false); assert.sameValue(current.constructor, realm.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_inner_break : admitted r#"var realm = $262.createRealm().global; var see = new realm.Function("return\r\nthis;"); var current; current = see.call(false); assert.sameValue(current.constructor, realm.Boolean); assert(current instanceof realm.Boolean); current = see.call(9); assert.sameValue(current.constructor, realm.Number); assert(current instanceof realm.Number); current = see.call("x"); assert.sameValue(current.constructor, realm.String); assert(current instanceof realm.String); "# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function probe(){ return (this instanceof Boolean); } assert.sameValue(probe.call(true), false); hazard();"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_line_break
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_unsupported_list
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_constructor_shadow
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_other_callee
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_class_shadow
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_unknown_subject
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_constructor_name
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_local_function
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_indirect_code
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_inner_break
#print axioms JsProof.Test262.FunctionThis.Boundary.excluded_trailing

end JsProof.Test262.FunctionThis.Boundary

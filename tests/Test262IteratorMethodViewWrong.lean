import Test262IteratorMethodView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodView.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodView.lexAll s | none
  let c ← IteratorMethodView.parse ts
  return IteratorMethodView.check c

theorem another : checked r#"const v=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'filter');assert.sameValue(Iterator.prototype.every,v.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = some false := by kernel_rfl
theorem other_owner : checked r#"const v=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'filter');assert.sameValue(Iterator.from,v.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = some false := by kernel_rfl
theorem locked : checked r#"const v=Reflect.getOwnPropertyDescriptor(Iterator,'from');assert.sameValue(Iterator.from,v.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodView.Wrong.another
#print axioms JsProof.Test262.IteratorMethodView.Wrong.other_owner
#print axioms JsProof.Test262.IteratorMethodView.Wrong.locked

end JsProof.Test262.IteratorMethodView.Wrong

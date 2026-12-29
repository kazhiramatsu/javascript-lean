import Test262IteratorMethodView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodView.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorMethodView.lexAll s | return false
  return (IteratorMethodView.parse ts).isSome

theorem excluded_shadow : admitted r#"const Reflect=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'drop');assert.sameValue(Iterator.prototype.drop,Reflect.value,'id');assert.sameValue(typeof Reflect.value,'function');assert.sameValue(Reflect.writable,true);"# = false := by kernel_rfl
theorem excluded_field : admitted r#"const v=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'drop');assert.sameValue(Iterator.prototype.drop,v.configurable,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = false := by kernel_rfl
theorem excluded_owner : admitted r#"const v=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'drop');assert.sameValue(Iterator.prototype.drop,u.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodView.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorMethodView.Boundary.excluded_field
#print axioms JsProof.Test262.IteratorMethodView.Boundary.excluded_owner

end JsProof.Test262.IteratorMethodView.Boundary

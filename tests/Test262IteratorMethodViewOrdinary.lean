import Test262IteratorMethodView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodView.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodView.lexAll s | none
  let c ← IteratorMethodView.parse ts
  return IteratorMethodView.check c

theorem own : checked r#"const v=Reflect.getOwnPropertyDescriptor(Iterator.prototype,'drop');assert.sameValue(Iterator.prototype.drop,v.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = some true := by kernel_rfl
theorem static_member : checked r#"const v=Reflect.getOwnPropertyDescriptor(Iterator,'from');assert.sameValue(Iterator.from,v.value,'id');assert.sameValue(typeof v.value,'function');assert.sameValue(v.writable,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodView.Ordinary.own
#print axioms JsProof.Test262.IteratorMethodView.Ordinary.static_member

end JsProof.Test262.IteratorMethodView.Ordinary

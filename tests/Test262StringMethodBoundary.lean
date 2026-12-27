import Test262StringMethod
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethod.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem alias : accepted "var m=String.prototype.valueOf;assert.sameValue(n.call('a'),'a');" = false := by kernel_rfl

theorem capture : accepted "var m=Number.prototype.valueOf;assert.sameValue(m.call('x'),'x');" = false := by kernel_rfl

theorem shadow : accepted "var String=String.prototype.valueOf;assert.sameValue(String.call('a'),'a');" = false := by kernel_rfl

theorem other : accepted "var o=$262.createRealm().global;var x=o.String.prototype.valueOf;assert.sameValue(x.call('a'),'a');" = false := by kernel_rfl

theorem body : accepted "var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call({toString:function(){return\n'x';}});});" = false := by kernel_rfl

theorem order : accepted "var m=String.prototype.valueOf;assert.throws(TypeError,function(){'a'+{toString:m};});" = false := by kernel_rfl

theorem wrongKey : accepted "var m=String.prototype.valueOf;assert.throws(TypeError,function(){'a'.concat({valueOf:m});});" = false := by kernel_rfl

theorem callback : accepted "var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call(boom());});" = false := by kernel_rfl

theorem tail : accepted "var m=String.prototype.valueOf;assert.sameValue(m.call('x'),'x');boom();" = false := by kernel_rfl

end JsProof.Test262.StringMethod.Boundary

#print axioms JsProof.Test262.StringMethod.Boundary.alias
#print axioms JsProof.Test262.StringMethod.Boundary.capture
#print axioms JsProof.Test262.StringMethod.Boundary.shadow
#print axioms JsProof.Test262.StringMethod.Boundary.other
#print axioms JsProof.Test262.StringMethod.Boundary.body
#print axioms JsProof.Test262.StringMethod.Boundary.order
#print axioms JsProof.Test262.StringMethod.Boundary.wrongKey
#print axioms JsProof.Test262.StringMethod.Boundary.callback
#print axioms JsProof.Test262.StringMethod.Boundary.tail

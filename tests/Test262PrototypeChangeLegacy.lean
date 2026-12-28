import Test262PrototypeChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChange.Legacy

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChange.parse ts
  guard (!helper)
  return PrototypeChange.check m true p

theorem fresh_method : checked .both false r#"var get=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').get;var x=Object.create(null);assert.sameValue(typeof get,'function');assert.sameValue(get.call(x),null);"# = some true := by kernel_rfl
theorem invalid_ignored : checked .both false r#"var set=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').set;var o={};assert.sameValue(set.call(o,99),undefined);assert.sameValue(set.call('text'),undefined);assert.sameValue(Object.getPrototypeOf(o),Object.prototype);"# = some true := by kernel_rfl
theorem call_null : checked .both false r#"var write=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__').set;assert.throws(TypeError,function(){write.call(null,7);});"# = some true := by kernel_rfl
theorem assign_cycle : checked .both false r#"var a={};var b=Object.create(a);assert.throws(TypeError,function(){a.__proto__=b;});assert.sameValue(Object.getPrototypeOf(a),Object.prototype);"# = some true := by kernel_rfl
theorem assign_closed : checked .both false r#"var p={};var b=Object.create(p);Object.preventExtensions(b);b.__proto__=p;assert.throws(TypeError,function(){b.__proto__=null;});assert.sameValue(Object.getPrototypeOf(b),p);"# = some true := by kernel_rfl
theorem assign_fixed : checked .both false r#"Object.prototype.__proto__=null;assert.throws(TypeError,function(){Object.prototype.__proto__={};});assert.sameValue(Object.getPrototypeOf(Object.prototype),null);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChange.Legacy.fresh_method
#print axioms JsProof.Test262.PrototypeChange.Legacy.invalid_ignored
#print axioms JsProof.Test262.PrototypeChange.Legacy.call_null
#print axioms JsProof.Test262.PrototypeChange.Legacy.assign_cycle
#print axioms JsProof.Test262.PrototypeChange.Legacy.assign_closed
#print axioms JsProof.Test262.PrototypeChange.Legacy.assign_fixed
end JsProof.Test262.PrototypeChange.Legacy

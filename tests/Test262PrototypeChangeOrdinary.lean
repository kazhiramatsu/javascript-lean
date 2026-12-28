import Test262PrototypeChange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChange.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChange.parse ts
  guard (!helper)
  return PrototypeChange.check m false p

theorem self_cycle : checked .both false r#"var a={};assert.sameValue(Reflect.setPrototypeOf(a,a),false);assert.throws(TypeError,function(){Object.setPrototypeOf(a,a);});assert.sameValue(Object.getPrototypeOf(a),Object.prototype);"# = some true := by kernel_rfl
theorem closed_same : checked .both false r#"var p={};var y=Object.create(p);Object.preventExtensions(y);assert.sameValue(Reflect.setPrototypeOf(y,p),true);assert.sameValue(Reflect.setPrototypeOf(y,null),false);assert.sameValue(Object.getPrototypeOf(y),p);"# = some true := by kernel_rfl
theorem repoint_parent : checked .both false r#"var p={};var o=Object.create(null);assert.sameValue(Object.setPrototypeOf(o,p),o);assert.sameValue(Reflect.setPrototypeOf(p,o),false);assert.sameValue(Object.getPrototypeOf(p),Object.prototype);"# = some true := by kernel_rfl
theorem shared_link : checked .both false r#"var stamp={};var base={badge:stamp};var o={};var result;result=Object.setPrototypeOf(o,base);assert.sameValue(result,o);assert(!Object.prototype.hasOwnProperty.call(o,'badge'),'not copied');assert.sameValue(o.badge,stamp);"# = some true := by kernel_rfl
theorem primitive_id : checked .both false r#"var s;s=Symbol('tag');assert.sameValue(Object.setPrototypeOf(s,null),s);assert.throws(TypeError,function(){Reflect.setPrototypeOf(s,null);});"# = some true := by kernel_rfl
theorem big_primitive : checked .both false r#"try{let {}=37n;}catch(err){throw new Test262Error('bind');}assert.sameValue(Object.setPrototypeOf(37n,null),37n);"# = some true := by kernel_rfl
theorem number_proto : checked .both false r#"assert.throws(TypeError,function(){Object.setPrototypeOf(2,3);});assert.throws(TypeError,function(){Reflect.setPrototypeOf({},Symbol(7));});"# = some true := by kernel_rfl
theorem fixed_root : checked .both false r#"assert.sameValue(Reflect.setPrototypeOf(Object.prototype,null),true);assert.throws(TypeError,function(){Object.setPrototypeOf(Object.prototype,{});});assert.sameValue(Object.getPrototypeOf(Object.prototype),null);"# = some true := by kernel_rfl
theorem missing_update : checked .both false r#"var o={};assert.throws(TypeError,function(){Object.setPrototypeOf(o);});assert.sameValue(Object.getPrototypeOf(o),Object.prototype);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChange.Ordinary.self_cycle
#print axioms JsProof.Test262.PrototypeChange.Ordinary.closed_same
#print axioms JsProof.Test262.PrototypeChange.Ordinary.repoint_parent
#print axioms JsProof.Test262.PrototypeChange.Ordinary.shared_link
#print axioms JsProof.Test262.PrototypeChange.Ordinary.primitive_id
#print axioms JsProof.Test262.PrototypeChange.Ordinary.big_primitive
#print axioms JsProof.Test262.PrototypeChange.Ordinary.number_proto
#print axioms JsProof.Test262.PrototypeChange.Ordinary.fixed_root
#print axioms JsProof.Test262.PrototypeChange.Ordinary.missing_update
end JsProof.Test262.PrototypeChange.Ordinary

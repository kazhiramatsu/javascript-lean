import Test262ReflectConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectConstruct.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectConstruct.parse ts
  return ReflectConstruct.check m helper p

theorem explicit_new_target : checked .both false r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,C);});assert.throws(TypeError,function(){Reflect.construct(C,src,undefined);});"# = some true := by kernel_rfl
theorem target_priority : checked .both false r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Reflect.construct(src,src);});assert.throws(TypeError,function(){Reflect.construct(C,null);});"# = some true := by kernel_rfl
theorem primitive_list : checked .both false r#"function F(){}assert.throws(TypeError,function(){Reflect.construct(F,false);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectConstruct.Ordinary.explicit_new_target
#print axioms JsProof.Test262.ReflectConstruct.Ordinary.target_priority
#print axioms JsProof.Test262.ReflectConstruct.Ordinary.primitive_list
end JsProof.Test262.ReflectConstruct.Ordinary

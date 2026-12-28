import Test262ReflectConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectConstruct.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectConstruct.parse ts
  return ReflectConstruct.check m helper p

theorem getter_threw : checked .both false r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Reflect.construct(C,src);});"# = some false := by kernel_rfl
theorem masked_getter : checked .both false r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,src);});"# = some false := by kernel_rfl
theorem primitive_class : checked .both false r#"function F(){}assert.throws(Test262Error,function(){Reflect.construct(F,false);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectConstruct.Wrong.getter_threw
#print axioms JsProof.Test262.ReflectConstruct.Wrong.masked_getter
#print axioms JsProof.Test262.ReflectConstruct.Wrong.primitive_class
end JsProof.Test262.ReflectConstruct.Wrong

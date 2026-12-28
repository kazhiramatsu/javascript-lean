import Test262ReflectConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectConstruct.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (ReflectConstruct.parse ts).isSome

theorem excluded_line_break : admitted r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw
new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,C);});assert.throws(TypeError,function(){Reflect.construct(C,src,undefined);});"# = false := by kernel_rfl
theorem excluded_arguments_getter : admitted r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(x){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,C);});assert.throws(TypeError,function(){Reflect.construct(C,src,undefined);});"# = false := by kernel_rfl
theorem excluded_other_key : admitted r#"function C(){}var src={};Object.defineProperty(src,"0",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,C);});assert.throws(TypeError,function(){Reflect.construct(C,src,undefined);});"# = false := by kernel_rfl
theorem excluded_rebound : admitted r#"function Reflect(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Reflect.construct(C,src,C);});assert.throws(TypeError,function(){Reflect.construct(C,src,undefined);});"# = false := by kernel_rfl
theorem excluded_extra_arg : admitted r#"function F(){}assert.throws(TypeError,function(){Reflect.construct(F,false,F,F);});"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"function C(){}var src={};Object.defineProperty(src,"length",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Reflect.construct(src,src);});assert.throws(TypeError,function(){Reflect.construct(C,null);});unseen();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_line_break
#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_arguments_getter
#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_other_key
#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_rebound
#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_extra_arg
#print axioms JsProof.Test262.ReflectConstruct.Boundary.excluded_tail
end JsProof.Test262.ReflectConstruct.Boundary

import Test262FunctionInstance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionInstance.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionInstance.lexAll s | none
  let c ← FunctionInstance.parse ts
  return FunctionInstance.check c

theorem through_wrapper : checked r#"var Maker=function(){}; var item=new Maker(); var Wrapper=Maker.bind(); assert.sameValue(Wrapper[Symbol.hasInstance](item),true);"# = some true := by kernel_rfl
theorem accessor_first : checked r#"var fetch=Object.getOwnPropertyDescriptor({get item(){}},'item').get; Object.defineProperty(fetch,'prototype',{get:function(){throw new Test262Error();}}); assert.sameValue(fetch[Symbol.hasInstance](9),false);assert.throws(Test262Error,function(){fetch[Symbol.hasInstance]({});});"# = some true := by kernel_rfl
theorem inherited_trap : checked r#"var view=new Proxy({}, {getPrototypeOf:function(){throw new Test262Error();}}); var row=Object.create(view); var Maker=function(){}; assert.throws(Test262Error,function(){Maker[Symbol.hasInstance](row);});"# = some true := by kernel_rfl
theorem bad_prototype : checked r#"var Maker=function(){}; Maker.prototype=Symbol(); assert.throws(TypeError,function(){Maker[Symbol.hasInstance]({});});"# = some true := by kernel_rfl
theorem inherited_parent : checked r#"var Maker=function(){}; var item=new Maker(); var second=Object.create(item); assert.sameValue(Maker[Symbol.hasInstance](second),true);"# = some true := by kernel_rfl
theorem explicit_receiver : checked r#"var Maker=function(){}; var item=new Maker(); assert.sameValue(Function.prototype[Symbol.hasInstance].call(Maker,item),true); assert.sameValue(Function.prototype[Symbol.hasInstance].call({}),false);"# = some true := by kernel_rfl
theorem anonymous_scalar : checked r#"assert.sameValue(function(){}[Symbol.hasInstance](Symbol()),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionInstance.Ordinary.through_wrapper
#print axioms JsProof.Test262.FunctionInstance.Ordinary.accessor_first
#print axioms JsProof.Test262.FunctionInstance.Ordinary.inherited_trap
#print axioms JsProof.Test262.FunctionInstance.Ordinary.bad_prototype
#print axioms JsProof.Test262.FunctionInstance.Ordinary.inherited_parent
#print axioms JsProof.Test262.FunctionInstance.Ordinary.explicit_receiver
#print axioms JsProof.Test262.FunctionInstance.Ordinary.anonymous_scalar

end JsProof.Test262.FunctionInstance.Ordinary

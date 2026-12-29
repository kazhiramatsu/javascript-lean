import Test262PrototypeGuards
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeGuards.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := PrototypeGuards.lexAll s | none
  let p ← PrototypeGuards.parse ts
  return PrototypeGuards.check m helper p

theorem visible : checked .both false r#"assert(Function.propertyIsEnumerable("prototype"));var total=6;for(var item in Function){if(item==="prototype"){total++;}}assert.sameValue(total,6);"# = some false := by kernel_rfl
theorem counted : checked .both false r#"assert(!Function.propertyIsEnumerable("prototype"));var total=6;for(var item in Function){if(item==="prototype"){total++;}}assert.sameValue(total,7);"# = some false := by kernel_rfl
theorem missing : checked .both true r#"verifyNotConfigurable(Object,"prototype");try{assert.sameValue(delete Object.prototype,false);}catch(err){if(err instanceof Test262Error){throw err;}assert(err instanceof TypeError);}if((Object.hasOwnProperty("prototype"))){throw new Test262Error("gone");}"# = some false := by kernel_rfl
theorem wrong_title : checked .both true r#"verifyProperty(Function.prototype,'name',{value:"Function",writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl
theorem wrong_return : checked .both true r#"var original=Function.prototype;verifyNotWritable(Function,"prototype",null,function(){return "trial";});assert.sameValue(Function.prototype,original);try{assert.sameValue(Function.prototype(),false);}catch(reason){throw new Test262Error("called"+reason);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGuards.Wrong.visible
#print axioms JsProof.Test262.PrototypeGuards.Wrong.counted
#print axioms JsProof.Test262.PrototypeGuards.Wrong.missing
#print axioms JsProof.Test262.PrototypeGuards.Wrong.wrong_title
#print axioms JsProof.Test262.PrototypeGuards.Wrong.wrong_return
end JsProof.Test262.PrototypeGuards.Wrong

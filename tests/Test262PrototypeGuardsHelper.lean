import Test262PrototypeGuards
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeGuards.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := PrototypeGuards.lexAll s | none
  let p ← PrototypeGuards.parse ts
  return PrototypeGuards.check m helper p

theorem retained : checked .both true r#"verifyNotConfigurable(Object,"prototype");try{assert.sameValue(delete Object.prototype,false);}catch(err){if(err instanceof Test262Error){throw err;}assert(err instanceof TypeError);}if(!(Object.hasOwnProperty("prototype"))){throw new Test262Error("gone");}"# = some true := by kernel_rfl
theorem empty_title : checked .both true r#"verifyProperty(Function.prototype,'name',{value:"",writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl
theorem retained_callable : checked .both true r#"var original=Function.prototype;verifyNotWritable(Function,"prototype",null,function(){return "trial";});assert.sameValue(Function.prototype,original);try{assert.sameValue(Function.prototype(),undefined);}catch(reason){throw new Test262Error("called"+reason);}"# = some true := by kernel_rfl
theorem uncallable_root : checked .both true r#"var saved=Object.prototype;verifyNotWritable(Object,"prototype",null,function(){return true;});assert.sameValue(Object.prototype,saved);try{Object.prototype();throw new Test262Error("call");}catch(fail){if(fail instanceof Test262Error){throw fail;}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGuards.Helper.retained
#print axioms JsProof.Test262.PrototypeGuards.Helper.empty_title
#print axioms JsProof.Test262.PrototypeGuards.Helper.retained_callable
#print axioms JsProof.Test262.PrototypeGuards.Helper.uncallable_root
end JsProof.Test262.PrototypeGuards.Helper

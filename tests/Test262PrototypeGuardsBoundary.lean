import Test262PrototypeGuards
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeGuards.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PrototypeGuards.lexAll s | return false
  return (PrototypeGuards.parse ts).isSome

theorem excluded_helper_alias : admitted r#"var saved=Object.prototype;verifyNotWritable(Function,"prototype",null,function(){return true;});assert.sameValue(Object.prototype,saved);try{Object.prototype();throw new Test262Error("call");}catch(fail){if(fail instanceof Test262Error){throw fail;}}"# = false := by kernel_rfl
theorem excluded_same_name : admitted r#"assert(!Function.propertyIsEnumerable("prototype"));var total=6;for(var total in Function){if(total==="prototype"){total++;}}assert.sameValue(total,6);"# = false := by kernel_rfl
theorem excluded_different_catch : admitted r#"verifyNotConfigurable(Object,"prototype");try{assert.sameValue(delete Object.prototype,false);}catch(err){if(err instanceof Test262Error){throw other;}assert(err instanceof TypeError);}if(!(Object.hasOwnProperty("prototype"))){throw new Test262Error("gone");}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var original=Function.prototype;verifyNotWritable(Function,"prototype",null,function(){return
"trial";});assert.sameValue(Function.prototype,original);try{assert.sameValue(Function.prototype(),undefined);}catch(reason){throw new Test262Error("called"+reason);}"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"assert(!Function.propertyIsEnumerable("prototype"));var total=6;for(var item in Function){if(item==="prototype"){total
++;}}assert.sameValue(total,6);"# = false := by kernel_rfl
theorem excluded_changed_member : admitted r#"verifyNotConfigurable(Object,"prototype");try{assert.sameValue(delete Function.prototype,false);}catch(err){if(err instanceof Test262Error){throw err;}assert(err instanceof TypeError);}if(!(Object.hasOwnProperty("prototype"))){throw new Test262Error("gone");}"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"verifyProperty(Function.prototype,'name',{value:calls(),writable:false,enumerable:false,configurable:true});"# = false := by kernel_rfl
theorem excluded_duplicate_key : admitted r#"verifyProperty(Function.prototype,'name',{value:"",value:"",writable:false,enumerable:false,configurable:true});"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_helper_alias
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_same_name
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_different_catch
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_newline
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_postfix
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_changed_member
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_side_effect
#print axioms JsProof.Test262.PrototypeGuards.Boundary.excluded_duplicate_key
end JsProof.Test262.PrototypeGuards.Boundary

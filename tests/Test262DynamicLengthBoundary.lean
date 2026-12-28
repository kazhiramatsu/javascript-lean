import Test262DynamicLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLength.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicLength.lexAll s | return false
  return (DynamicLength.parse ts).isSome

theorem excluded_protected_set : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); var previous=worker.length;verifyNotWritable(worker,"length",worker,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==3){throw new Test262Error("unchanged");}"# = false := by kernel_rfl
theorem excluded_helper_pair : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); var previous=worker.length;verifyNotWritable(previous,"length",null,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==3){throw new Test262Error("unchanged");}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); var worker=worker.length;verifyNotWritable(worker,"length",null,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==3){throw new Test262Error("unchanged");}"# = false := by kernel_rfl
theorem excluded_different_key : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert(delete worker.name); assert(!worker.hasOwnProperty("length")); assert.notSameValue(worker.length,11);"# = false := by kernel_rfl
theorem excluded_catch_swallow : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("prototype")); var previous=worker.prototype; verifyNotConfigurable(worker,"prototype"); try{assert.sameValue(delete worker.prototype,false);}catch(fault){if(fault instanceof Test262Error){} assert(fault instanceof TypeError);} if(worker.prototype!==previous){throw new Test262Error("identity");}"# = false := by kernel_rfl
theorem excluded_rewrite_intrinsic : admitted r#"var Function=new Function("first,second","first",""); assert(Function.hasOwnProperty("length")); assert.sameValue(Function.length,3);"# = false := by kernel_rfl
theorem excluded_split_operator : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("prototype")); var previous=worker.prototype; verifyNotConfigurable(worker,"prototype"); try{assert.sameValue(delete worker.prototype,false);}catch(fault){if(fault instanceof Test262Error){throw fault;} assert(fault instanceof TypeError);} if(worker.prototype! ==previous){throw new Test262Error("identity");}"# = false := by kernel_rfl
theorem excluded_local_shadow : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); for(var k in worker){if(k=="length"){var worker=true;}} assert(!worker);"# = false := by kernel_rfl
theorem excluded_separate_object : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); for(var k in Object){if(k=="length"){var found=true;}} assert(!found);"# = false := by kernel_rfl
theorem excluded_mistyped_name : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("prototype")); var previous=worker.prototype; verifyNotConfigurable(worker,"prototype"); try{assert.sameValue(delete worker.prototype,false);}catch(fault){if(fault instanceof Test262Error){throw fault;} assert(other instanceof TypeError);} if(worker.prototype!==previous){throw new Test262Error("identity");}"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); assert.sameValue(worker.length,3);unknown();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_protected_set
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_helper_pair
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_alias
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_different_key
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_catch_swallow
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_rewrite_intrinsic
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_split_operator
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_local_shadow
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_separate_object
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_mistyped_name
#print axioms JsProof.Test262.DynamicLength.Boundary.excluded_injected

end JsProof.Test262.DynamicLength.Boundary

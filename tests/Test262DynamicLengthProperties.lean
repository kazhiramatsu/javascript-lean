import Test262DynamicLength
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLength.Properties

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicLength.lexAll s | none
  let c ← DynamicLength.parse ts
  return DynamicLength.check true c

theorem no_write : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); var previous=worker.length;verifyNotWritable(worker,"length",null,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==3){throw new Test262Error("unchanged");}"# = some true := by kernel_rfl
theorem saved_prototype : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("prototype")); var previous=worker.prototype; verifyNotConfigurable(worker,"prototype"); try{assert.sameValue(delete worker.prototype,false);}catch(fault){if(fault instanceof Test262Error){throw fault;} assert(fault instanceof TypeError);} if(worker.prototype!==previous){throw new Test262Error("identity");}"# = some true := by kernel_rfl
theorem assume_arity : checked r#"var worker=new Function("first,second","first",""); assert(worker.hasOwnProperty("length")); var previous=worker.length;verifyNotWritable(worker,"length",null,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==2){throw new Test262Error("unchanged");}"# = some false := by kernel_rfl
theorem wrong_empty : checked r#"var worker=new Function(""); assert(worker.hasOwnProperty("length")); var previous=worker.length;verifyNotWritable(worker,"length",null,function(){});assert.sameValue(worker.length,previous);try{worker.length();throw new Test262Error("call");}catch(fault){if(fault instanceof Test262Error){throw fault;}} if(worker.length!==3){throw new Test262Error("unchanged");}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicLength.Properties.no_write
#print axioms JsProof.Test262.DynamicLength.Properties.saved_prototype
#print axioms JsProof.Test262.DynamicLength.Properties.assume_arity
#print axioms JsProof.Test262.DynamicLength.Properties.wrong_empty

end JsProof.Test262.DynamicLength.Properties

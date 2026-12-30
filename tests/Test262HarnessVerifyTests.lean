import Test262HarnessVerify
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessVerify.Examples
open Objects

def accepts (s : String) := ((lex s).toOption.bind parse).any approved

example : accepts "assert.throws(Test262Error,()=>{verifyProperty();},\"bad\");assert.throws(Test262Error,()=>{verifyProperty(Object);},\"bad\");assert.throws(Test262Error,()=>{verifyProperty(Object,\"a\");},\"bad\");" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{verifyProperty(Object,\"foo\",{});},\"bad\");" = true := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{verifyProperty({},\"hasOwnProperty\",{});},\"bad\");" = true := by kernel_rfl
example : accepts "assert(verifyProperty({},\"hasOwnProperty\",undefined));" = true := by kernel_rfl
example : accepts "var sample={bar:undefined,get baz(){}};assert.sameValue(verifyProperty(sample,\"foo\",undefined),true,\"unset\");assert.throws(Test262Error,()=>{verifyProperty(sample,\"baz\",undefined);},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={bar:undefined,get baz(){}};assert.throws(Test262Error,()=>{verifyProperty(sample,\"bar\",undefined);},\"bad\");" = true := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"a\",{value:NaN}));" = true := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:-0}));assert.throws(Test262Error,()=>{verifyProperty(obj,\"b\",{value:0});},\"bad\");" = true := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:-0}));assert.throws(Test262Error,function(){verifyProperty(obj,\"b\",{value:0});},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert(verifyProperty(sample,\"foo\",{value:83}));" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",42);},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",null);},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",true);},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",\"value\");},\"bad\");" = true := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",Symbol(1));},\"bad\");" = true := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = true := by kernel_rfl
example : accepts "" = false := by kernel_rfl
example : accepts "var sample={foo:83};" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};" = false := by kernel_rfl
example : accepts "assert(verifyProperty(Object));" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{verifyProperty(Object,\"foo\",undefined);},\"bad\");" = false := by kernel_rfl
example : accepts "assert(verifyProperty({},\"hasOwnProperty\",{}));" = false := by kernel_rfl
example : accepts "var sample={bar:undefined,get baz(){}};assert.sameValue(verifyProperty(sample,\"bar\",undefined),true,\"unset\");assert.throws(Test262Error,()=>{verifyProperty(sample,\"baz\",undefined);},\"bad\");" = false := by kernel_rfl
example : accepts "var sample={bar:undefined,get baz(){}};assert.sameValue(verifyProperty(sample,\"foo\",undefined),true,\"unset\");assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",undefined);},\"bad\");" = false := by kernel_rfl
example : accepts "var sample={bar:undefined,get baz(){}};assert.sameValue(verifyProperty(sample,\"foo\",undefined),false,\"unset\");assert.throws(Test262Error,()=>{verifyProperty(sample,\"baz\",undefined);},\"bad\");" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:0}));" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert.throws(Test262Error,()=>{verifyProperty(obj,\"a\",{value:NaN});},\"bad\");" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:-0}));assert.throws(Test262Error,()\n=>{verifyProperty(obj,\"b\",{value:0});},\"bad\");" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:-0}));assert.throws(Test262Error,()=>x=>{verifyProperty(obj,\"b\",{value:0});},\"bad\");" = false := by kernel_rfl
example : accepts "var obj={a:NaN,b:-0,};assert(verifyProperty(obj,\"b\",{value:-0}));assert.throws(TypeError,()=>{verifyProperty(obj,\"b\",{value:0});},\"bad\");" = false := by kernel_rfl
example : accepts "var sample={foo:83};assert(verifyProperty(sample,\"foo\",true));" = false := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(sample,\"foo\",{});},\"bad\");" = false := by kernel_rfl
example : accepts "var sample={foo:83};assert(verifyProperty(sample,\"foo\",undefined));" = false := by kernel_rfl
example : accepts "var sample={foo:83};assert.throws(Test262Error,()=>{verifyProperty(obj,\"a\",{});},\"bad\");" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{verifyProperty(Object,\"name\",{});},\"bad\");" = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,()=>{verifyProperty(sample,'foo',null);},\"bad\");" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 11; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18, prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:11});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=false;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message===\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor===Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}" = false := by kernel_rfl
example : accepts "var threw=false;var object=Object.defineProperty({},\"prop\",{value:11});try{verifyProperty(object,\"prop\",{value:18});}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"kind\"+err.constructor.name+\"x\");}if(err.message!==\"prop descriptor value should be 18; prop value should be 18\"){throw new Error(\"text\");}}if(threw===false){throw new Error(\"missing\");}f();" = false := by kernel_rfl

end JsProof.Test262.HarnessVerify.Examples

#print axioms JsProof.Test262.HarnessVerify.inherited_still_absent
#print axioms JsProof.Test262.HarnessVerify.absent_iff
#print axioms JsProof.Test262.HarnessVerify.successful_value
#print axioms JsProof.Test262.HarnessVerify.caught_sound
#print axioms JsProof.Test262.HarnessVerify.observed
#print axioms JsProof.Test262.HarnessVerify.step_sound
#print axioms JsProof.Test262.HarnessVerify.traced
#print axioms JsProof.Test262.HarnessVerify.sound


#print axioms JsProof.Test262.HarnessVerify.verified
#print axioms JsProof.Test262.HarnessVerify.diagnostic_exact
#print axioms JsProof.Test262.HarnessVerify.omitted_rejected

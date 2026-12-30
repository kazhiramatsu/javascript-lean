import Test262HarnessProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessProbe.Examples
open Objects

def accepts (s : String) := ((lex s).toOption.bind parse).any approved

example : accepts "var array=[5,6,7];verifyWritable(array,\"length\");assert.sameValue(array.length,3,\"size\");" = true := by kernel_rfl
example : accepts "Object.defineProperty(this,\"Object\",{configurable:true,value:Object});verifyConfigurable(this,\"Object\");" = true := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyWritable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:false});try{verifyConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};var s=Symbol(\"1\");Object.defineProperty(obj,s,{enumerable:true});try{verifyNotEnumerable(obj,s);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{enumerable:false});try{verifyEnumerable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{writable:false});try{verifyWritable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:false,value:8});verifyNotWritable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = true := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{enumerable:true,value:8});verifyEnumerable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:true});try{verifyNotConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{writable:false});try{verifyWritable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Test262Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = true := by kernel_rfl
example : accepts "" = false := by kernel_rfl
example : accepts "var array=[5,6,7];verifyWritable(array,\"length\");assert.sameValue(array.length,2,\"size\");" = false := by kernel_rfl
example : accepts "var array=[5,6,7];verifyWritable(array,\"size\");assert.sameValue(array.length,3,\"size\");" = false := by kernel_rfl
example : accepts "var array=[5,6,7];verifyNotWritable(array,\"length\");assert.sameValue(array.length,3,\"size\");" = false := by kernel_rfl
example : accepts "var array=[5,6,7,8];verifyWritable(array,\"length\");assert.sameValue(array.length,3,\"size\");" = false := by kernel_rfl
example : accepts "Object.defineProperty(this,\"Object\",{configurable:false,value:Object});verifyConfigurable(this,\"Object\");" = false := by kernel_rfl
example : accepts "Object.defineProperty({},\"Object\",{configurable:true,value:Object});verifyConfigurable(this,\"Object\");" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyWritable(obj,\"a\");if(obj.a!==7){throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{enumerable:true,value:8});verifyWritable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:100000});verifyWritable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyNotWritable(obj,\"a\");if(obj.a!==8){throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyWritable(obj,\"a\");if(obj.a===8){throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyWritable(obj,\"a\");if(obj.a!==8){throw\nnew Error(\"value\");}" = false := by kernel_rfl
example : accepts "var obj={};Object.defineProperty(obj,\"a\",{writable:true,value:8});verifyWritable(obj,\"a\");if(obj.a!==8){x();throw new Error(\"value\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:false});try{verifyConfigurable(obj,\"a\");}catch(err){threw=false;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:false});try{verifyConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor===Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:false});try{verifyConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:false});try{verifyConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===true){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{configurable:true});try{verifyConfigurable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};var s=Symbol(\"1\");Object.defineProperty(obj,s,{enumerable:true});try{verifyEnumerable(obj,s);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};var s=Symbol(\"1\");Object.defineProperty(obj,\"1\",{enumerable:true});try{verifyNotEnumerable(obj,s);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};var s=Symbol(\"1\");Object.defineProperty(obj,Symbol(\"1\"),{enumerable:true});try{verifyNotEnumerable(obj,s);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{writable:true});try{verifyWritable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}" = false := by kernel_rfl
example : accepts "var threw=false;var obj={};Object.defineProperty(obj,\"a\",{enumerable:false});try{verifyEnumerable(obj,\"a\");}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"x\"+err.constructor.name+\"y\");}}if(threw===false){throw new Test262Error(\"z\");}f();" = false := by kernel_rfl

end JsProof.Test262.HarnessProbe.Examples

#print axioms JsProof.Test262.HarnessProbe.defined
#print axioms JsProof.Test262.HarnessProbe.short_circuit
#print axioms JsProof.Test262.HarnessProbe.returned
#print axioms JsProof.Test262.HarnessProbe.writable_readback
#print axioms JsProof.Test262.HarnessProbe.deleted
#print axioms JsProof.Test262.HarnessProbe.caught_sound
#print axioms JsProof.Test262.HarnessProbe.observed
#print axioms JsProof.Test262.HarnessProbe.sound


#print axioms JsProof.Test262.HarnessProbe.verified
#print axioms JsProof.Test262.HarnessProbe.caught_needs_throw
#print axioms JsProof.Test262.HarnessProbe.length_grows_first

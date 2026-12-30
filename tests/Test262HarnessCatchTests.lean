import Test262HarnessCatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessCatch.Tests

open JsProof.Values


def inspect (mode : Helper) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : mismatch [1,2,5,4] 0 = some 2 := by kernel_rfl
example : mismatch [8,9] 7 = none := by kernel_rfl
example : inspect .detach "var $262={detachArrayBuffer(){throw new Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"custom\"){throw new Error(`Expected error message: ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = some true := by kernel_rfl
example : inspect .detach "var $262={detachArrayBuffer(){throw new Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"custom\"){throw new Error(`Expected error message: ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .missing "var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==ReferenceError){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some true := by kernel_rfl
example : inspect .missing "var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .order "assert(checkSequence([1,2]));var threw=false;try{checkSequence([1,3,2]);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some true := by kernel_rfl
example : inspect .order "assert(checkSequence([1,2]));var threw=false;try{checkSequence([1,3,2]);}catch(err){threw=true;if(err.constructor!==Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .typed "var threw=false;try{testTypedArrayConversions({},()=>{});}catch(err){threw=true;if(err.constructor!==TypeError){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some true := by kernel_rfl
example : inspect .typed "var threw=false;try{testTypedArrayConversions({},()=>{});}catch(err){threw=true;if(err.constructor!==Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .detach "var $262={detachArrayBuffer(){throw new Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"other\"){throw new Error(`Expected error message: ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .detach "var $262={detachArrayBuffer(){throw\nnew Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"custom\"){throw new Error(`Expected error message: ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = none := by kernel_rfl
example : inspect .detach "var $262={detachArrayBuffer(){throw new Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"custom\"){throw new Error(`Expected error message ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = none := by kernel_rfl
example : inspect .missing "var $262={detachArrayBuffer(){throw new Test262Error(\"custom\");},destroy(){}};var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}if(err.message!==\"custom\"){throw new Error(`Expected error message: ${err.message}`);}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .detach "var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=true;if(err.constructor!==ReferenceError){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .missing "var ab=new ArrayBuffer(1);var threw=false;try{$DETACHBUFFER(ab);}catch(err){threw=false;if(err.constructor!==ReferenceError){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = none := by kernel_rfl
example : inspect .order "assert(checkSequence([2,2]));var threw=false;try{checkSequence([1,3,2]);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .order "assert(checkSequence([1,2]));var threw=false;try{checkSequence([1,2,3]);}catch(err){threw=true;if(err.constructor!==Test262Error){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = some false := by kernel_rfl
example : inspect .typed "var threw=false;try{testTypedArrayConversions({},()\n=>{});}catch(err){threw=true;if(err.constructor!==TypeError){throw new Error(\"ctor\"+err.constructor.name+\"!\");}}if(threw===false){throw new Error(\"missing\");}" = none := by kernel_rfl

end JsProof.Test262.HarnessCatch.Tests

#print axioms JsProof.Test262.HarnessCatch.Helper
#print axioms JsProof.Test262.HarnessCatch.Call
#print axioms JsProof.Test262.HarnessCatch.Call.helper
#print axioms JsProof.Test262.HarnessCatch.Program
#print axioms JsProof.Test262.HarnessCatch.mismatch
#print axioms JsProof.Test262.HarnessCatch.First
#print axioms JsProof.Test262.HarnessCatch.first_iff
#print axioms JsProof.Test262.HarnessCatch.consecutive
#print axioms JsProof.Test262.HarnessCatch.comma
#print axioms JsProof.Test262.HarnessCatch.diagnostic
#print axioms JsProof.Test262.HarnessCatch.recorded
#print axioms JsProof.Test262.HarnessCatch.array
#print axioms JsProof.Test262.HarnessCatch.check
#print axioms JsProof.Test262.HarnessCatch.checked
#print axioms JsProof.Test262.HarnessCatch.unexpected
#print axioms JsProof.Test262.HarnessCatch.context
#print axioms JsProof.Test262.HarnessCatch.absent
#print axioms JsProof.Test262.HarnessCatch.unresolved
#print axioms JsProof.Test262.HarnessCatch.Method
#print axioms JsProof.Test262.HarnessCatch.realHost
#print axioms JsProof.Test262.HarnessCatch.delegated
#print axioms JsProof.Test262.HarnessCatch.buffer
#print axioms JsProof.Test262.HarnessCatch.stub
#print axioms JsProof.Test262.HarnessCatch.suffix
#print axioms JsProof.Test262.HarnessCatch.typed
#print axioms JsProof.Test262.HarnessCatch.rethrown
#print axioms JsProof.Test262.HarnessCatch.prepare
#print axioms JsProof.Test262.HarnessCatch.order_ready
#print axioms JsProof.Test262.HarnessCatch.content
#print axioms JsProof.Test262.HarnessCatch.inspect
#print axioms JsProof.Test262.HarnessCatch.inspected
#print axioms JsProof.Test262.HarnessCatch.handler
#print axioms JsProof.Test262.HarnessCatch.run
#print axioms JsProof.Test262.HarnessCatch.Execution
#print axioms JsProof.Test262.HarnessCatch.executed
#print axioms JsProof.Test262.HarnessCatch.Runs
#print axioms JsProof.Test262.HarnessCatch.approved
#print axioms JsProof.Test262.HarnessCatch.complete
#print axioms JsProof.Test262.HarnessCatch.approved_iff
#print axioms JsProof.Test262.HarnessCatch.scan
#print axioms JsProof.Test262.HarnessCatch.lex
#print axioms JsProof.Test262.HarnessCatch.Decode.entries
#print axioms JsProof.Test262.HarnessCatch.Decode.sequence
#print axioms JsProof.Test262.HarnessCatch.Decode.host
#print axioms JsProof.Test262.HarnessCatch.Decode.beginTry
#print axioms JsProof.Test262.HarnessCatch.Decode.invocation
#print axioms JsProof.Test262.HarnessCatch.Decode.expected
#print axioms JsProof.Test262.HarnessCatch.Decode.diagnosticText
#print axioms JsProof.Test262.HarnessCatch.Decode.isStub
#print axioms JsProof.Test262.HarnessCatch.parse
#print axioms JsProof.Test262.HarnessCatch.Pass
#print axioms JsProof.Test262.HarnessCatch.verified
#print axioms JsProof.Test262.HarnessCatch.Pass.replay

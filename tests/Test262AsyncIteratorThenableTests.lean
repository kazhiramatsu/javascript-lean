import Test262AsyncIteratorThenable
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorThenable.verify
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.first
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.closed
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.increment
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.completed_leave
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.no_second_cleanup
#print axioms JsProof.Test262.AsyncIteratorThenable.Producer.one_cleanup
#print axioms JsProof.Test262.AsyncIteratorThenable.read_value
#print axioms JsProof.Test262.AsyncIteratorThenable.captured
#print axioms JsProof.Test262.AsyncIteratorThenable.exact_receiver
#print axioms JsProof.Test262.AsyncIteratorThenable.throw_converts
#print axioms JsProof.Test262.AsyncIteratorThenable.delayed
#print axioms JsProof.Test262.AsyncIteratorThenable.Body.supported
#print axioms JsProof.Test262.AsyncIteratorThenable.action_is_settlement
#print axioms JsProof.Test262.AsyncIteratorThenable.invoked
#print axioms JsProof.Test262.AsyncIteratorThenable.keeps_error
#print axioms JsProof.Test262.AsyncIteratorThenable.no_result_read
#print axioms JsProof.Test262.AsyncIteratorThenable.call_once
#print axioms JsProof.Test262.AsyncIteratorThenable.write_first
#print axioms JsProof.Test262.AsyncIteratorThenable.propagated
#print axioms JsProof.Test262.AsyncIteratorThenable.sync_error_now
#print axioms JsProof.Test262.AsyncIteratorThenable.async_error_later
#print axioms JsProof.Test262.AsyncIteratorThenable.cleanup_returns_throw
#print axioms JsProof.Test262.AsyncIteratorThenable.one_argument
#print axioms JsProof.Test262.AsyncIteratorThenable.run_iff
#print axioms JsProof.Test262.AsyncIteratorThenable.completion
#print axioms JsProof.Test262.AsyncIteratorThenable.Passed.cleanup
#print axioms JsProof.Test262.AsyncIteratorThenable.Passed.once
#print axioms JsProof.Test262.AsyncIteratorThenable.check_iff
#print axioms JsProof.Test262.AsyncIteratorThenable.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorThenable.passBoth
#print axioms JsProof.Test262.AsyncIteratorThenable.lexAll
#print axioms JsProof.Test262.AsyncIteratorThenable.parse
#print axioms JsProof.Test262.AsyncIteratorThenable.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem counted : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet awaitCounter=0;\nconst inputThenable={then(resolve,reject){awaitCounter++;resolve(expectedValue);},};\nconst input=[inputThenable].values();\nawait Array.fromAsync(input,async v=>v);assert.sameValue(awaitCounter,1);});" = true :=
  by kernel_rfl

theorem identity : accepted "asyncTest(async()=>{\nconst expectedValue={};\nconst expected=[expectedValue];\nconst inputThenable={then(resolve,reject){resolve(expectedValue);},};\nconst input={length:1,0:inputThenable,};\nconst output=await Array.fromAsync(input,v=>v);assert.compareArray(output,expected);});" = true :=
  by kernel_rfl

theorem cleanupOnce : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet finallyCounter=0;\nconst inputThenable={then(resolve,reject){reject();},};\nfunction *createInput(){try{yield inputThenable;}finally{finallyCounter ++;}}\nconst input=createInput();try{await Array.fromAsync(input);}finally{assert.sameValue(finallyCounter,1);}});" = true :=
  by kernel_rfl

theorem detached : accepted "asyncTest(async()=>{\nconst expectedValue={};\nconst inputThenable={then(resolve,reject){resolve(expectedValue);},};\nconst input={length:1,0:inputThenable,};\nconst output=Array.fromAsync(input,async v=>{throw new Test262Error(\"deliberate\");});\nassert.throwsAsync(Test262Error,()=>output);});" = true :=
  by kernel_rfl

theorem methodThrows : accepted "asyncTest(async()=>{\nconst expectedValue={};\nconst inputThenable={then(resolve,reject){throw new Test262Error();},};\nconst input=[inputThenable].values();\nconst output=Array.fromAsync(input);\nawait assert.throwsAsync(Test262Error,()=>output);});" = true :=
  by kernel_rfl

theorem synchronous : accepted "asyncTest(async()=>{\nconst input={length:1,0:0,};\nconst output=Array.fromAsync(input,v=>{throw new Test262Error(\"e\");});\nassert.throwsAsync(Test262Error,()=>output);});" = true :=
  by kernel_rfl

theorem countedTwice : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet awaitCounter=0;\nconst inputThenable={then(resolve,reject){awaitCounter++;resolve(expectedValue);},};\nconst input=[inputThenable].values();\nawait Array.fromAsync(input,async v=>v);assert.sameValue(awaitCounter,2);});" = false :=
  by kernel_rfl

theorem wrongError : accepted "asyncTest(async()=>{\nconst expectedValue={};\nconst inputThenable={then(resolve,reject){throw new Test262Error();},};\nconst input=[inputThenable].values();\nconst output=Array.fromAsync(input);\nawait assert.throwsAsync(RangeError,()=>output);});" = false :=
  by kernel_rfl

theorem wrongCleanup : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet finallyCounter=0;\nconst inputThenable={then(resolve,reject){reject();},};\nfunction *createInput(){try{yield inputThenable;}finally{finallyCounter ++;}}\nconst input=createInput();try{await Array.fromAsync(input);}finally{assert.sameValue(finallyCounter,0);}});" = false :=
  by kernel_rfl

theorem rejectNotAbrupt : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet finallyCounter=0;\nconst inputThenable={then(resolve,reject){resolve(expectedValue);},};\nfunction *createInput(){try{yield inputThenable;}finally{finallyCounter ++;}}\nconst input=createInput();try{await Array.fromAsync(input);}finally{assert.sameValue(finallyCounter,1);}});" = false :=
  by kernel_rfl

theorem yieldBreak : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet finallyCounter=0;\nconst inputThenable={then(resolve,reject){reject();},};\nfunction *createInput(){try{yield/*\n*/inputThenable;}finally{finallyCounter ++;}}\nconst input=createInput();try{await Array.fromAsync(input);}finally{assert.sameValue(finallyCounter,1);}});" = false :=
  by kernel_rfl

theorem badAsyncArrow : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet awaitCounter=0;\nconst inputThenable={then(resolve,reject){awaitCounter++;resolve(expectedValue);},};\nconst input=[inputThenable].values();\nawait Array.fromAsync(input,async\nv=>v);assert.sameValue(awaitCounter,1);});" = false :=
  by kernel_rfl

theorem badThrow : accepted "asyncTest(async()=>{\nconst expectedValue={};\nconst inputThenable={then(resolve,reject){throw\nnew Test262Error();},};\nconst input=[inputThenable].values();\nconst output=Array.fromAsync(input);\nawait assert.throwsAsync(Test262Error,()=>output);});" = false :=
  by kernel_rfl

theorem postfixBreak : accepted "asyncTest(async()=>{\nconst expectedValue={};\nlet awaitCounter=0;\nconst inputThenable={then(resolve,reject){awaitCounter\n++;resolve(expectedValue);},};\nconst input=[inputThenable].values();\nawait Array.fromAsync(input,async v=>v);assert.sameValue(awaitCounter,1);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorThenable

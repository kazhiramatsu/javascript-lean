import Test262AsyncIteratorTwin
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorTwin.Read.no_missing
#print axioms JsProof.Test262.AsyncIteratorTwin.examined
#print axioms JsProof.Test262.AsyncIteratorTwin.own
#print axioms JsProof.Test262.AsyncIteratorTwin.other
#print axioms JsProof.Test262.AsyncIteratorTwin.stored
#print axioms JsProof.Test262.AsyncIteratorTwin.retained
#print axioms JsProof.Test262.AsyncIteratorTwin.parked
#print axioms JsProof.Test262.AsyncIteratorTwin.released
#print axioms JsProof.Test262.AsyncIteratorTwin.resumed
#print axioms JsProof.Test262.AsyncIteratorTwin.looked
#print axioms JsProof.Test262.AsyncIteratorTwin.waiting
#print axioms JsProof.Test262.AsyncIteratorTwin.pulled
#print axioms JsProof.Test262.AsyncIteratorTwin.launched
#print axioms JsProof.Test262.AsyncIteratorTwin.advanced
#print axioms JsProof.Test262.AsyncIteratorTwin.closed
#print axioms JsProof.Test262.AsyncIteratorTwin.preexisting_throw
#print axioms JsProof.Test262.AsyncIteratorTwin.preserved
#print axioms JsProof.Test262.AsyncIteratorTwin.started
#print axioms JsProof.Test262.AsyncIteratorTwin.run_iff
#print axioms JsProof.Test262.AsyncIteratorTwin.completion
#print axioms JsProof.Test262.AsyncIteratorTwin.both_observed
#print axioms JsProof.Test262.AsyncIteratorTwin.results
#print axioms JsProof.Test262.AsyncIteratorTwin.check_iff
#print axioms JsProof.Test262.AsyncIteratorTwin.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorTwin.passBoth
#print axioms JsProof.Test262.AsyncIteratorTwin.lexAll
#print axioms JsProof.Test262.AsyncIteratorTwin.parse
#print axioms JsProof.Test262.AsyncIteratorTwin.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem concurrentValues : accepted "asyncTest(async function(){let p=Array.fromAsync([7,8]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([4],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()=>p);});" = true :=
  by kernel_rfl

theorem alreadyEnded : accepted "asyncTest(async function(){let p=Array.fromAsync([]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([5],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()=>p);});" = true :=
  by kernel_rfl

theorem noError : accepted "asyncTest(async function(){let p=Array.fromAsync([9]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()=>p);});" = false :=
  by kernel_rfl

theorem differentPrototype : accepted "asyncTest(async function(){let p=Array.fromAsync([7,8]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Object.prototype);p=Array.fromAsync([4],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()=>p);});" = false :=
  by kernel_rfl

theorem badConstructor : accepted "asyncTest(async function(){let p=Array.fromAsync([7,8]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([4],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Error,()=>p);});" = false :=
  by kernel_rfl

theorem noASI : accepted "asyncTest(async function(){let p=Array.fromAsync([7,8]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([4],()=>{throw new Test262Error(\"stop\");}) assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()=>p);});" = false :=
  by kernel_rfl

theorem badArrow : accepted "asyncTest(async function(){let p=Array.fromAsync([7,8]);assert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);p=Array.fromAsync([4],()=>{throw new Test262Error(\"stop\");})\nassert(p instanceof Promise);assert.sameValue(Object.getPrototypeOf(p),Promise.prototype);await assert.throwsAsync(Test262Error,()\n=>p);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorTwin

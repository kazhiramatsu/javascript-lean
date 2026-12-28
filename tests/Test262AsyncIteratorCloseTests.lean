import Test262AsyncIteratorClose
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorClose.Read.joined
#print axioms JsProof.Test262.AsyncIteratorClose.selected
#print axioms JsProof.Test262.AsyncIteratorClose.prepared
#print axioms JsProof.Test262.AsyncIteratorClose.refused
#print axioms JsProof.Test262.AsyncIteratorClose.before_construct
#print axioms JsProof.Test262.AsyncIteratorClose.ready_queue
#print axioms JsProof.Test262.AsyncIteratorClose.reserved
#print axioms JsProof.Test262.AsyncIteratorClose.object_read
#print axioms JsProof.Test262.AsyncIteratorClose.no_return
#print axioms JsProof.Test262.AsyncIteratorClose.returned
#print axioms JsProof.Test262.AsyncIteratorClose.preexisting_throw
#print axioms JsProof.Test262.AsyncIteratorClose.keeps_throw
#print axioms JsProof.Test262.AsyncIteratorClose.waiting_return
#print axioms JsProof.Test262.AsyncIteratorClose.sync_mapper
#print axioms JsProof.Test262.AsyncIteratorClose.mapped_later
#print axioms JsProof.Test262.AsyncIteratorClose.wrong_argument
#print axioms JsProof.Test262.AsyncIteratorClose.incompatible
#print axioms JsProof.Test262.AsyncIteratorClose.required
#print axioms JsProof.Test262.AsyncIteratorClose.run_iff
#print axioms JsProof.Test262.AsyncIteratorClose.complete
#print axioms JsProof.Test262.AsyncIteratorClose.check_iff
#print axioms JsProof.Test262.AsyncIteratorClose.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorClose.passBoth
#print axioms JsProof.Test262.AsyncIteratorClose.lexAll
#print axioms JsProof.Test262.AsyncIteratorClose.parse
#print axioms JsProof.Test262.AsyncIteratorClose.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem failedCallback : accepted "let closed=false;const iterator={next(){return {value:3,done:false};},return(){closed=true;return {done:true};},[Symbol.iterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,async (val)=>{assert.sameValue(val,3);throw new Error('synthetic');}));assert(closed)});" = true :=
  by kernel_rfl

theorem returnAsync : accepted "let closed=false;const iterator={next(){return Promise.resolve({value:3,done:false});},return(){closed=true;return Promise.resolve({done:true});},[Symbol.asyncIterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,(val)=>{assert.sameValue(val,3);throw new Error('synthetic');}));assert(closed)});" = true :=
  by kernel_rfl

theorem keepFirst : accepted "let returnCalled=false;const iterator={next(){return Promise.resolve({value:3,done:false});},return(){returnCalled=true;return Promise.reject(new Error('closing'));},[Symbol.asyncIterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Test262Error,()=>Array.fromAsync(iterator,()=>{throw new Test262Error('synthetic');}));assert(returnCalled)});" = true :=
  by kernel_rfl

theorem wrongCtor : accepted "let returnCalled=false;const iterator={next(){return Promise.resolve({value:3,done:false});},return(){returnCalled=true;return Promise.reject(new Error('closing'));},[Symbol.asyncIterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,()=>{throw new Test262Error('synthetic');}));assert(returnCalled)});" = false :=
  by kernel_rfl

theorem wrongValue : accepted "let closed=false;const iterator={next(){return Promise.resolve({value:3,done:false});},return(){closed=true;return Promise.resolve({done:true});},[Symbol.asyncIterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,async (val)=>{assert.sameValue(val,4);throw new Error('synthetic');}));assert(closed)});" = false :=
  by kernel_rfl

theorem badReceiver : accepted "let closed=false;const iterator={next(){return {value:3,done:false};},return(){closed=true;return {done:true};},[Symbol.iterator](){return iterator;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,(val)=>{assert.sameValue(val,3);throw new Error('synthetic');}));assert(closed)});" = false :=
  by kernel_rfl

theorem asi : accepted "let closed=false;const iterator={next(){return {value:3,done:false};},return(){closed=true;return {done:true};},[Symbol.iterator](){return this;}} asyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,async (val)=>{assert.sameValue(val,3);throw new Error('synthetic');}));assert(closed)});" = false :=
  by kernel_rfl

theorem mapperLine : accepted "let closed=false;const iterator={next(){return {value:3,done:false};},return(){closed=true;return {done:true};},[Symbol.iterator](){return this;}}\nasyncTest(async()=>{await assert.throwsAsync(Error,()=>Array.fromAsync(iterator,async\n(val)=>{assert.sameValue(val,3);throw new Error('synthetic');}));assert(closed)});" = false :=
  by kernel_rfl

theorem literal : accepted "asyncTest(async function(){const input=[Promise.resolve(8)].values();const outputPromise=Array.fromAsync(input,async v=>{throw new Error;});await assert.throwsAsync(Error,()=>outputPromise);});" = true :=
  by kernel_rfl

theorem noCall : accepted "asyncTest(async function(){const input=[].values();const outputPromise=Array.fromAsync(input,async v=>{throw new Error;});await assert.throwsAsync(Error,()=>outputPromise);});" = false :=
  by kernel_rfl

theorem lock : accepted "asyncTest(async function(){function MyArray(){Object.defineProperty(this,0,{enumerable:true,writable:true,configurable:false,value:0});}let closed=false;const iterator={next(){return {value:3,done:false};},return(){closed=true;return {done:true};},[Symbol.iterator](){return this;}}\nawait assert.throwsAsync(TypeError,()=>Array.fromAsync.call(MyArray,iterator));assert(closed);});" = true :=
  by kernel_rfl
-- Different errors may have the same constructor. The payload and
-- the reactions received by every subscriber still use the first one.
theorem same_constructor_distinct_objects {s t : World} {dst a b ks}
    (distinct : a ≠ b) (waiting : s.tasks.lookup dst = some (.pending ks))
    (done : resumeThrow s dst (.object a) (.rejected (.object b)) = some t) :
    t.tasks.lookup dst ≠ some (.settled (.rejected (.object b))) ∧
    t.tasks.queue = s.tasks.queue ++ Async.jobs ks (.rejected (.object a)) := by
  obtain ⟨settled,_,queued⟩ := keeps_payload waiting done
  refine ⟨?_,queued⟩
  rw [settled]
  intro h
  cases h
  exact distinct rfl

end JsProof.Test262.AsyncIteratorClose

#print axioms JsProof.Test262.AsyncIteratorClose.keeps_payload
#print axioms JsProof.Test262.AsyncIteratorClose.same_constructor_distinct_objects

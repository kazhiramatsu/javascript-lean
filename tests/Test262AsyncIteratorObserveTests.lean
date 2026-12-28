import Test262AsyncIteratorObserve
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorObserve.pushed
#print axioms JsProof.Test262.AsyncIteratorObserve.accessor
#print axioms JsProof.Test262.AsyncIteratorObserve.observed
#print axioms JsProof.Test262.AsyncIteratorObserve.newObserver
#print axioms JsProof.Test262.AsyncIteratorObserve.reflected
#print axioms JsProof.Test262.AsyncIteratorObserve.checkedAfterEffects
#print axioms JsProof.Test262.AsyncIteratorObserve.observed_get
#print axioms JsProof.Test262.AsyncIteratorObserve.observed_call
#print axioms JsProof.Test262.AsyncIteratorObserve.converted
#print axioms JsProof.Test262.AsyncIteratorObserve.primitiveLength
#print axioms JsProof.Test262.AsyncIteratorObserve.missing
#print axioms JsProof.Test262.AsyncIteratorObserve.preferred
#print axioms JsProof.Test262.AsyncIteratorObserve.fallback
#print axioms JsProof.Test262.AsyncIteratorObserve.both_missing
#print axioms JsProof.Test262.AsyncIteratorObserve.captured
#print axioms JsProof.Test262.AsyncIteratorObserve.destination
#print axioms JsProof.Test262.AsyncIteratorObserve.returned
#print axioms JsProof.Test262.AsyncIteratorObserve.distinct_waits
#print axioms JsProof.Test262.AsyncIteratorObserve.uncopied
#print axioms JsProof.Test262.AsyncIteratorObserve.advanced
#print axioms JsProof.Test262.AsyncIteratorObserve.await_fifo
#print axioms JsProof.Test262.AsyncIteratorObserve.ordered
#print axioms JsProof.Test262.AsyncIteratorObserve.captured_length
#print axioms JsProof.Test262.AsyncIteratorObserve.at_index
#print axioms JsProof.Test262.AsyncIteratorObserve.confirmed
#print axioms JsProof.Test262.AsyncIteratorObserve.arrays
#print axioms JsProof.Test262.AsyncIteratorObserve.initialized
#print axioms JsProof.Test262.AsyncIteratorObserve.settlement
#print axioms JsProof.Test262.AsyncIteratorObserve.run_iff
#print axioms JsProof.Test262.AsyncIteratorObserve.delivered_once
#print axioms JsProof.Test262.AsyncIteratorObserve.observed_arrays
#print axioms JsProof.Test262.AsyncIteratorObserve.check_iff
#print axioms JsProof.Test262.AsyncIteratorObserve.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorObserve.passBoth
#print axioms JsProof.Test262.AsyncIteratorObserve.lexAll
#print axioms JsProof.Test262.AsyncIteratorObserve.parse
#print axioms JsProof.Test262.AsyncIteratorObserve.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem case_priority : accepted "asyncTest(async function(){function*syncGen(){for(let i=0;i<2;i++){yield i*3;}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,syncGen,'q');TemporalHelpers.observeProperty(actual,items,Symbol.iterator,syncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = true :=
  by kernel_rfl

theorem case_promised : accepted "asyncTest(async function(){function*asyncGen(){for(let i=0;i<2;i++){yield Promise.resolve(i*3);}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.iterator,asyncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.iterator]\"]);});" = true :=
  by kernel_rfl

theorem case_direct : accepted "asyncTest(async function(){async function*asyncGen(){for(let i=0;i<2;i++){yield Promise.resolve(i*3);}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,asyncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = true :=
  by kernel_rfl

theorem case_indexed : accepted "asyncTest(async function(){const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,null,'q');TemporalHelpers.observeProperty(actual,items,Symbol.iterator,undefined,'q');TemporalHelpers.observeProperty(actual,items,'length',1,'q');TemporalHelpers.observeProperty(actual,items,0,4,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[4]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\",\"get q[Symbol.iterator]\",\"get q.length\",\"get q[0]\"]);});" = true :=
  by kernel_rfl

theorem case_wrapped : accepted "asyncTest(async function(){const actual=[];const items=TemporalHelpers.propertyBagObserver(actual,{length:1,0:Promise.resolve(8)},'q');const result=await Array.fromAsync(items);assert.compareArray(result,[8]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\",\"get q[Symbol.iterator]\",\"get q.length\",\"get q.length.valueOf\",\"call q.length.valueOf\",\"get q[0]\"]);});" = true :=
  by kernel_rfl

theorem case_skipAbsent : accepted "asyncTest(async function(){const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,null,'q');TemporalHelpers.observeProperty(actual,items,0,5,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = true :=
  by kernel_rfl

theorem case_wrongOrder : accepted "asyncTest(async function(){const actual=[];const items=TemporalHelpers.propertyBagObserver(actual,{length:1,0:Promise.resolve(8)},'q');const result=await Array.fromAsync(items);assert.compareArray(result,[8]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\",\"get q[Symbol.iterator]\",\"get q.length\",\"get q[0]\"]);});" = false :=
  by kernel_rfl

theorem case_badCounter : accepted "asyncTest(async function(){function*syncGen(){for(let i=0;i<2;i++){yield i*3;}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,syncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,4]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = false :=
  by kernel_rfl

theorem case_wrongMethod : accepted "asyncTest(async function(){function*syncGen(){for(let i=0;i<2;i++){yield i*3;}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,syncGen,'q');TemporalHelpers.observeProperty(actual,items,Symbol.iterator,syncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\",\"get q[Symbol.iterator]\"]);});" = false :=
  by kernel_rfl

theorem case_twice : accepted "asyncTest(async function(){const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,null,'q');TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,null,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = false :=
  by kernel_rfl

theorem case_promisedValue : accepted "asyncTest(async function(){function*asyncGen(){for(let i=0;i<2;i++){yield Promise.resolve(i*3);}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,asyncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = false :=
  by kernel_rfl

theorem case_line : accepted "asyncTest(async function(){function*syncGen(){for(let i=0;i<2;i++){yield\ni*3;}}const actual=[];const items={};TemporalHelpers.observeProperty(actual,items,Symbol.asyncIterator,syncGen,'q');const result=await Array.fromAsync(items);assert.compareArray(result,[0,3]);assert.compareArray(actual,[\"get q[Symbol.asyncIterator]\"]);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorObserve

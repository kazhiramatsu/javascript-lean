import Test262AsyncIteratorMap
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorMap.verify
#print axioms JsProof.Test262.AsyncIteratorMap.Read.refuses
#print axioms JsProof.Test262.AsyncIteratorMap.exact_product
#print axioms JsProof.Test262.AsyncIteratorMap.emitted
#print axioms JsProof.Test262.AsyncIteratorMap.awaited
#print axioms JsProof.Test262.AsyncIteratorMap.Loop.transition
#print axioms JsProof.Test262.AsyncIteratorMap.async_first
#print axioms JsProof.Test262.AsyncIteratorMap.captured
#print axioms JsProof.Test262.AsyncIteratorMap.target
#print axioms JsProof.Test262.AsyncIteratorMap.ignores_argument
#print axioms JsProof.Test262.AsyncIteratorMap.two_waits
#print axioms JsProof.Test262.AsyncIteratorMap.untouched
#print axioms JsProof.Test262.AsyncIteratorMap.first_delegate
#print axioms JsProof.Test262.AsyncIteratorMap.exact_length
#print axioms JsProof.Test262.AsyncIteratorMap.only_in_range
#print axioms JsProof.Test262.AsyncIteratorMap.before_next
#print axioms JsProof.Test262.AsyncIteratorMap.waits
#print axioms JsProof.Test262.AsyncIteratorMap.invokes_once
#print axioms JsProof.Test262.AsyncIteratorMap.no_await_input
#print axioms JsProof.Test262.AsyncIteratorMap.reference_written
#print axioms JsProof.Test262.AsyncIteratorMap.obtained
#print axioms JsProof.Test262.AsyncIteratorMap.installed
#print axioms JsProof.Test262.AsyncIteratorMap.first_thenable
#print axioms JsProof.Test262.AsyncIteratorMap.first_install
#print axioms JsProof.Test262.AsyncIteratorMap.identity
#print axioms JsProof.Test262.AsyncIteratorMap.inspected
#print axioms JsProof.Test262.AsyncIteratorMap.run_iff
#print axioms JsProof.Test262.AsyncIteratorMap.completion
#print axioms JsProof.Test262.AsyncIteratorMap.Passed.count
#print axioms JsProof.Test262.AsyncIteratorMap.Passed.encoded
#print axioms JsProof.Test262.AsyncIteratorMap.check_iff
#print axioms JsProof.Test262.AsyncIteratorMap.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorMap.passBoth
#print axioms JsProof.Test262.AsyncIteratorMap.lexAll
#print axioms JsProof.Test262.AsyncIteratorMap.parse
#print axioms JsProof.Test262.AsyncIteratorMap.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem scaled : accepted "async function* asyncGen(){for(let i=0;i<3;i++){yield Promise.resolve(i*3);}}\nasync function asyncMap(val,ix){return Promise.resolve(val*ix);}\nasyncTest(async()=>{const result=await Array.fromAsync({[Symbol.asyncIterator]:asyncGen},asyncMap);assert.compareArray(result,[0,3,12]);});" = true :=
  by kernel_rfl

theorem normal : accepted "function* syncGen(){for(let i=0;i<3;i++){yield i*3;}}\nfunction syncMap(val,ix){return val*ix;}\nasyncTest(async()=>{const result=await Array.fromAsync({[Symbol.iterator]:syncGen},syncMap);assert.compareArray(result,[0,3,12]);});" = true :=
  by kernel_rfl

theorem sized : accepted "const arrayLike={length:2,0:6,1:Promise.resolve(4),2:2};\nasync function asyncMap(val,ix){return Promise.resolve(val*ix);}\nasyncTest(async()=>{const result=await Array.fromAsync(arrayLike,asyncMap);assert.compareArray(result,[0,4]);});" = true :=
  by kernel_rfl

theorem counted : accepted "asyncTest(async()=>{async function* generateInput(){yield* [1,3];}const input=generateInput();let awaitCounter=0;await Array.fromAsync(input,v=>{return {then(resolve,reject){awaitCounter++;resolve(v);},};});assert.sameValue(awaitCounter,2);});" = true :=
  by kernel_rfl

theorem clipped : accepted "asyncTest(async()=>{let awaitCounter=0;const input={length:2,0:1,1:Promise.resolve(7),2:Promise.resolve(9)};await Array.fromAsync(input,async v=>{return {then(resolve,reject){awaitCounter++;resolve(v);},};});assert.sameValue(awaitCounter,2);});" = true :=
  by kernel_rfl

theorem delegated : accepted "asyncTest(async()=>{const expected=[2,5];async function* generateInput(){yield* expected;}const input=generateInput();const output=await Array.fromAsync(input);assert.compareArray(output,expected);});" = true :=
  by kernel_rfl

theorem promiseSlot : accepted "asyncTest(async()=>{const prom=Promise.resolve({});const expected=[prom];function createInput(){return {[Symbol.asyncIterator](){let i=0;return {async next(){if(i>0){return {done:true};}i++;return {value:prom,done:false};},};},};}const input=createInput();const output=await Array.fromAsync(input);assert.compareArray(output,expected,\"identity\");});" = true :=
  by kernel_rfl

theorem wrongProduct : accepted "async function* asyncGen(){for(let i=0;i<3;i++){yield Promise.resolve(i*3);}}\nasync function asyncMap(val,ix){return Promise.resolve(val*ix);}\nasyncTest(async()=>{const result=await Array.fromAsync({[Symbol.asyncIterator]:asyncGen},asyncMap);assert.compareArray(result,[0,3,6]);});" = false :=
  by kernel_rfl

theorem extraSlot : accepted "asyncTest(async()=>{let awaitCounter=0;const input={length:2,0:1,1:Promise.resolve(7),2:Promise.resolve(9)};await Array.fromAsync(input,async v=>{return {then(resolve,reject){awaitCounter++;resolve(v);},};});assert.sameValue(awaitCounter,3);});" = false :=
  by kernel_rfl

theorem wrongSource : accepted "function* syncGen(){for(let i=0;i<3;i++){yield i*3;}}\nfunction syncMap(val,ix){return val*ix;}\nasyncTest(async()=>{const result=await Array.fromAsync({[Symbol.asyncIterator]:syncGen},syncMap);assert.compareArray(result,[0,3,12]);});" = false :=
  by kernel_rfl

theorem missingYield : accepted "async function* asyncGen(){for(let i=0;i<3;i++){yield/*\r*/Promise.resolve(i*3);}}\nasync function asyncMap(val,ix){return Promise.resolve(val*ix);}\nasyncTest(async()=>{const result=await Array.fromAsync({[Symbol.asyncIterator]:asyncGen},asyncMap);assert.compareArray(result,[0,3,12]);});" = false :=
  by kernel_rfl

theorem delegateAsi : accepted "asyncTest(async()=>{const expected=[2,5];async function* generateInput(){yield\n* expected;}const input=generateInput();const output=await Array.fromAsync(input);assert.compareArray(output,expected);});" = false :=
  by kernel_rfl

theorem awaitingTooMuch : accepted "asyncTest(async()=>{const prom=Promise.resolve({});const expected=[prom];function createInput(){return {[Symbol.asyncIterator](){let i=0;return {async next(){if(i>0){return {done:true};}i++;return {value:await prom,done:false};},};},};}const input=createInput();const output=await Array.fromAsync(input);assert.compareArray(output,expected,\"identity\");});" = false :=
  by kernel_rfl

theorem wrongPostfix : accepted "asyncTest(async()=>{const prom=Promise.resolve({});const expected=[prom];function createInput(){return {[Symbol.asyncIterator](){let i=0;return {async next(){if(i>0){return {done:true};}i\n++;return {value:prom,done:false};},};},};}const input=createInput();const output=await Array.fromAsync(input);assert.compareArray(output,expected,\"identity\");});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorMap

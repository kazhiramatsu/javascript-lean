import Test262AsyncIteratorWait
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorWait
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorWait.is_pending
#print axioms JsProof.Test262.AsyncIteratorWait.checkpoint
#print axioms JsProof.Test262.AsyncIteratorWait.queues_release
#print axioms JsProof.Test262.AsyncIteratorWait.one_tick
#print axioms JsProof.Test262.AsyncIteratorWait.preserved
#print axioms JsProof.Test262.AsyncIteratorWait.arbitrary_count
#print axioms JsProof.Test262.AsyncIteratorWait.pending_all
#print axioms JsProof.Test262.AsyncIteratorWait.replays
#print axioms JsProof.Test262.AsyncIteratorWait.run_iff
#print axioms JsProof.Test262.AsyncIteratorWait.completion
#print axioms JsProof.Test262.AsyncIteratorWait.check_iff
#print axioms JsProof.Test262.AsyncIteratorWait.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorWait.passBoth
#print axioms JsProof.Test262.AsyncIteratorWait.lexAll
#print axioms JsProof.Test262.AsyncIteratorWait.parse
#print axioms JsProof.Test262.AsyncIteratorWait.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem waits : accepted "let resolveReturn;\nconst iterator={next(){return Promise.resolve({value:6,done:false});},\nreturn(){return new Promise((resolve)=>{resolveReturn=resolve;});},\n[Symbol.asyncIterator](){return this;}};\nasyncTest(async()=>{\nlet settled=false;\nconst resultPromise=Array.fromAsync(iterator,()=>{throw new Error(\"mapper\")});\nresultPromise.then(()=>{settled=true;},()=>{settled=true;});\nfor(let i=0;i<2;i++){await 0;}\nassert.sameValue(typeof resolveReturn,'function');assert.sameValue(settled,false);\nresolveReturn({});\nawait assert.throwsAsync(Error,()=>resultPromise);\nassert(settled);});" = true :=
  by kernel_rfl

theorem early : accepted "let resolveReturn;\nconst iterator={next(){return Promise.resolve({value:6,done:false});},\nreturn(){return new Promise((resolve)=>{resolveReturn=resolve;});},\n[Symbol.asyncIterator](){return this;}};\nasyncTest(async()=>{\nlet settled=false;\nconst resultPromise=Array.fromAsync(iterator,()=>{throw new Error(\"mapper\")});\nresultPromise.then(()=>{settled=true;},()=>{settled=true;});\nfor(let i=0;i<0;i++){await 0;}\nassert.sameValue(typeof resolveReturn,'function');assert.sameValue(settled,false);\nresolveReturn({});\nawait assert.throwsAsync(Error,()=>resultPromise);\nassert(settled);});" = false :=
  by kernel_rfl

theorem alreadySettled : accepted "let resolveReturn;\nconst iterator={next(){return Promise.resolve({value:6,done:false});},\nreturn(){return new Promise((resolve)=>{resolveReturn=resolve;});},\n[Symbol.asyncIterator](){return this;}};\nasyncTest(async()=>{\nlet settled=false;\nconst resultPromise=Array.fromAsync(iterator,()=>{throw new Error(\"mapper\")});\nresultPromise.then(()=>{settled=true;},()=>{settled=true;});\nfor(let i=0;i<2;i++){await 0;}\nassert.sameValue(typeof resolveReturn,'function');assert.sameValue(settled,true);\nresolveReturn({});\nawait assert.throwsAsync(Error,()=>resultPromise);\nassert(settled);});" = false :=
  by kernel_rfl

theorem wrongOrigin : accepted "let resolveReturn;\nconst iterator={next(){return Promise.resolve({value:6,done:false});},\nreturn(){return new Promise((resolve)=>{resolveReturn=resolve;});},\n[Symbol.asyncIterator](){return this;}};\nasyncTest(async()=>{\nlet settled=false;\nconst resultPromise=Array.fromAsync(iterator,()=>{throw new Error(\"mapper\")});\nresultPromise.then(()=>{settled=true;},()=>{settled=true;});\nfor(let i=0;i<2;i++){await 0;}\nassert.sameValue(typeof resolveReturn,'function');assert.sameValue(settled,false);\nresolveReturn({});\nawait assert.throwsAsync(TypeError,()=>resultPromise);\nassert(settled);});" = false :=
  by kernel_rfl

theorem wrongCall : accepted "let resolveReturn;\nconst iterator={next(){return Promise.resolve({value:6,done:false});},\nreturn(){return new Promise((resolve)=>{resolveReturn=resolve;});},\n[Symbol.asyncIterator](){return this;}};\nasyncTest(async()=>{\nlet settled=false;\nconst resultPromise=Array.fromAsync(iterator,()=>{throw new Error(\"mapper\")});\nresultPromise.then(()=>{settled=true;},()=>{settled=true;});\nfor(let i=0;i<2;i++){await 0;}\nassert.sameValue(typeof resolveReturn,'function');assert.sameValue(settled,false);\nresolveReturn(2);\nawait assert.throwsAsync(Error,()=>resultPromise);\nassert(settled);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorWait

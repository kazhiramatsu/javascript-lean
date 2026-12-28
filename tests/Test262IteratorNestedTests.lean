import Test262IteratorNested
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorNested.getter_fresh
#print axioms JsProof.Test262.IteratorNested.close_acquired
#print axioms JsProof.Test262.IteratorNested.counted_request
#print axioms JsProof.Test262.IteratorNested.receiver_kept
#print axioms JsProof.Test262.IteratorNested.before_replace
#print axioms JsProof.Test262.IteratorNested.before_rejection
#print axioms JsProof.Test262.IteratorNested.read_field
#print axioms JsProof.Test262.IteratorNested.request_iff
#print axioms JsProof.Test262.IteratorNested.repeated_return
#print axioms JsProof.Test262.IteratorNested.error_iff
#print axioms JsProof.Test262.IteratorNested.thrown
#print axioms JsProof.Test262.IteratorNested.step_iff
#print axioms JsProof.Test262.IteratorNested.steps_iff
#print axioms JsProof.Test262.IteratorNested.run_iff
#print axioms JsProof.Test262.IteratorNested.check_iff
#print axioms JsProof.Test262.IteratorNested.Passed.unique
#print axioms JsProof.Test262.IteratorNested.passBoth
#print axioms JsProof.Test262.IteratorNested.lexAll
#print axioms JsProof.Test262.IteratorNested.parse
#print axioms JsProof.Test262.IteratorNested.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem exhaustion : accepted "let returnGets=3;let count=1;let innerIterator={next(){if(++count>1){return {done:true,value:55,};}return {done:false,value:7,};},get return(){++returnGets;return function(){return {};};},};let iterator=['v'].values().flatMap(()=>innerIterator);let result=iterator.next();assert.sameValue(result.done,true);assert.sameValue(returnGets,3);" = true :=
  by kernel_rfl

theorem cacheNext : accepted "let nextGets=2;let count=5;let innerIterator={get next(){++nextGets;return function(){return {done:false,value:++count,};};},};let iterator=['v'].values().flatMap(()=>innerIterator);iterator.next();let {value,done}=iterator.next();assert.sameValue(value,7);assert.sameValue(nextGets,3);" = true :=
  by kernel_rfl

theorem abruptOuter : accepted "let outerReturnCalls=2;let innerReturnCalls=4;class TestIterator extends Iterator { next(){return {done:false,value:'s',};} return(){++outerReturnCalls;return {};} }const innerIterator={[Symbol.iterator](){return this;},next(){throw new Test262Error();},return(){++innerReturnCalls;return {};},};const iterator=new TestIterator().flatMap(()=>innerIterator);assert.throws(Test262Error,function(){iterator.next();});assert.sameValue(outerReturnCalls,3);assert.sameValue(innerReturnCalls,4);" = true :=
  by kernel_rfl

theorem closedAndReplaced : accepted "function* g(){yield -1;}let closed=g();closed.return();closed.return=function(){throw new Test262Error();};let iter=g().flatMap(v=>closed);let {done,value}=iter.next();assert.sameValue(done,true);" = true :=
  by kernel_rfl

theorem primitive : accepted "function* g(){yield -1;}let iter=g();let mapperCalls=2;iter=iter.flatMap(v=>{++mapperCalls;return 0n;});assert.sameValue(mapperCalls,2);assert.throws(TypeError,function(){iter.next();});assert.sameValue(mapperCalls,3);" = true :=
  by kernel_rfl

theorem sentOnce : accepted "let returnCount=2;function* g(){yield -1;}let iter=g().flatMap(v=>({next(){return {done:false,value:'s',};},return(){++returnCount;return {};},}));let {value,done}=iter.next();assert.sameValue(value,\"s\");iter.return();iter.return();assert.sameValue(returnCount,3);" = true :=
  by kernel_rfl

theorem extraClose : accepted "let returnGets=3;let count=1;let innerIterator={next(){if(++count>1){return {done:true,value:55,};}return {done:false,value:7,};},get return(){++returnGets;return function(){return {};};},};let iterator=['v'].values().flatMap(()=>innerIterator);let result=iterator.next();assert.sameValue(result.done,true);assert.sameValue(returnGets,4);" = false :=
  by kernel_rfl

theorem extraGet : accepted "let nextGets=2;let count=5;let innerIterator={get next(){++nextGets;return function(){return {done:false,value:++count,};};},};let iterator=['v'].values().flatMap(()=>innerIterator);iterator.next();let {value,done}=iterator.next();assert.sameValue(value,7);assert.sameValue(nextGets,4);" = false :=
  by kernel_rfl

theorem extraInner : accepted "let outerReturnCalls=2;let innerReturnCalls=4;class TestIterator extends Iterator { next(){return {done:false,value:'s',};} return(){++outerReturnCalls;return {};} }const innerIterator={[Symbol.iterator](){return this;},next(){throw new Test262Error();},return(){++innerReturnCalls;return {};},};const iterator=new TestIterator().flatMap(()=>innerIterator);assert.throws(Test262Error,function(){iterator.next();});assert.sameValue(outerReturnCalls,3);assert.sameValue(innerReturnCalls,5);" = false :=
  by kernel_rfl

theorem wrongReason : accepted "let outerReturnCalls=2;let innerReturnCalls=4;class TestIterator extends Iterator { next(){return {done:false,value:'s',};} return(){++outerReturnCalls;return {};} }const innerIterator={[Symbol.iterator](){return this;},next(){throw new Test262Error();},return(){++innerReturnCalls;return {};},};const iterator=new TestIterator().flatMap(()=>innerIterator);assert.throws(TypeError,function(){iterator.next();});assert.sameValue(outerReturnCalls,3);assert.sameValue(innerReturnCalls,4);" = false :=
  by kernel_rfl

theorem sentTwice : accepted "let returnCount=2;function* g(){yield -1;}let iter=g().flatMap(v=>({next(){return {done:false,value:'s',};},return(){++returnCount;return {};},}));let {value,done}=iter.next();assert.sameValue(value,\"s\");iter.return();iter.return();assert.sameValue(returnCount,4);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorNested

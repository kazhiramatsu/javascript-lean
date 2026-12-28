import Test262IteratorAccess
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Append.fresh_set
#print axioms JsProof.Objects.Iteration.Append.go_iff
#print axioms JsProof.Objects.Iteration.Append.plan
#print axioms JsProof.Test262.IteratorAccess.acquired
#print axioms JsProof.Test262.IteratorAccess.generated_step
#print axioms JsProof.Test262.IteratorAccess.post_test
#print axioms JsProof.Test262.IteratorAccess.accumulator
#print axioms JsProof.Test262.IteratorAccess.direct_step
#print axioms JsProof.Test262.IteratorAccess.acquired_once
#print axioms JsProof.Test262.IteratorAccess.eager_iff
#print axioms JsProof.Test262.IteratorAccess.invoked
#print axioms JsProof.Test262.IteratorAccess.drained_sound
#print axioms JsProof.Test262.IteratorAccess.destructured
#print axioms JsProof.Test262.IteratorAccess.compared
#print axioms JsProof.Test262.IteratorAccess.observed
#print axioms JsProof.Test262.IteratorAccess.run_iff
#print axioms JsProof.Test262.IteratorAccess.Completed.unique
#print axioms JsProof.Test262.IteratorAccess.Completed.all_checks
#print axioms JsProof.Test262.IteratorAccess.accept_iff
#print axioms JsProof.Test262.IteratorAccess.passBoth
#print axioms JsProof.Test262.IteratorAccess.lexAll
#print axioms JsProof.Test262.IteratorAccess.parse
#print axioms JsProof.Test262.IteratorAccess.Program.both
#print axioms JsProof.Test262.IteratorAccess.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem singleRead : accepted "let nextGets=2;let nextCalls=1;class CountingIterator extends Iterator{get next(){++nextGets;let iter=(function*(){yield 9;yield 6;})();return function(){++nextCalls;return iter.next();};}}let iterator=new CountingIterator();for(const value of iterator.drop(1));assert.sameValue(nextGets,3);assert.sameValue(nextCalls,4);" Program.both = true :=
  by kernel_rfl

theorem readTwice : accepted "let nextGets=2;let nextCalls=1;class CountingIterator extends Iterator{get next(){++nextGets;let iter=(function*(){yield 9;yield 6;})();return function(){++nextCalls;return iter.next();};}}let iterator=new CountingIterator();for(const value of iterator.drop(1));assert.sameValue(nextGets,4);assert.sameValue(nextCalls,4);" Program.both = false :=
  by kernel_rfl

theorem returnBreak : accepted "let nextGets=2;let nextCalls=1;class CountingIterator extends Iterator{get next(){++nextGets;let iter=(function*(){yield 9;yield 6;})();return function(){++nextCalls;return\niter.next();};}}let iterator=new CountingIterator();for(const value of iterator.drop(1));assert.sameValue(nextGets,3);assert.sameValue(nextCalls,4);" Program.both = false :=
  by kernel_rfl

theorem testAfter : accepted "let nextGets=1;class TestIterator extends Iterator{get next(){++nextGets;let counter=2;return function(){if(counter<0){return {done:true,value:undefined};}else{return {done:false,value:--counter};}};}}let iterator=new TestIterator();assert.compareArray(iterator.toArray(),[1,0,-1]);assert.sameValue(nextGets,2);" Program.helpers = true :=
  by kernel_rfl

theorem testBefore : accepted "let nextGets=1;class TestIterator extends Iterator{get next(){++nextGets;let counter=2;return function(){if(counter<=0){return {done:true,value:undefined};}else{return {done:false,value:--counter};}};}}let iterator=new TestIterator();assert.compareArray(iterator.toArray(),[1,0,-1]);assert.sameValue(nextGets,2);" Program.helpers = false :=
  by kernel_rfl

theorem unseeded : accepted "let nextGets=1;class TestIterator extends Iterator{get next(){++nextGets;let counter=2;return function(){if(counter<0){return {done:true,value:undefined};}else{return {done:false,value:--counter};}};}}let iterator=new TestIterator();assert.sameValue(iterator.reduce(x=>x),1);assert.sameValue(nextGets,2);" Program.both = true :=
  by kernel_rfl

theorem borrowedNext : accepted "let iter={get next(){let count=2;return function(){--count;return count>=0?{done:false,value:count}:{done:true,value:undefined};};},};const takeIter=Iterator.prototype.take.call(iter,2);let {done,value}=takeIter.next();assert.sameValue(value,1);" Program.both = true :=
  by kernel_rfl

theorem rebind : accepted "let iter={get next(){let count=2;return function(){--count;return count>=0?{done:false,value:count}:{done:true,value:undefined};};},};let fnCalls=2;iter=Iterator.prototype.flatMap.call(iter,function(v){++fnCalls;return [v];});for(let e of iter);assert.sameValue(fnCalls,4);" Program.both = true :=
  by kernel_rfl

theorem mutatingReducer : accepted "let iter={get next(){let count=2;return function(){--count;return count>=0?{done:false,value:count}:{done:true,value:undefined};};},};let reducerCalls=1;let result=Iterator.prototype.reduce.call(iter,function(memo,v){++reducerCalls;memo.push(v);return memo;},[]);assert.compareArray(result,[1,0]);assert.sameValue(reducerCalls,3);" Program.helpers = true :=
  by kernel_rfl

theorem wrongOrder : accepted "let iter={get next(){let count=2;return function(){--count;return count>=0?{done:false,value:count}:{done:true,value:undefined};};},};let reducerCalls=1;let result=Iterator.prototype.reduce.call(iter,function(memo,v){++reducerCalls;memo.push(v);return memo;},[]);assert.compareArray(result,[0,1]);assert.sameValue(reducerCalls,3);" Program.helpers = false :=
  by kernel_rfl

theorem wrongValue : accepted "let iter={get next(){let count=2;return function(){--count;return count>=0?{done:false,value:count}:{done:true,value:undefined};};},};const takeIter=Iterator.prototype.take.call(iter,2);let {done,value}=takeIter.next();assert.sameValue(value,0);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorAccess

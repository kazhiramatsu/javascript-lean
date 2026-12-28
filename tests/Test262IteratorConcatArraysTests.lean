import Test262IteratorConcatArrays
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatArrays
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorConcatArrays.forwarded
#print axioms JsProof.Test262.IteratorConcatArrays.forwarded_call
#print axioms JsProof.Test262.IteratorConcatArrays.expanded
#print axioms JsProof.Test262.IteratorConcatArrays.filled
#print axioms JsProof.Test262.IteratorConcatArrays.concatenated
#print axioms JsProof.Test262.IteratorConcatArrays.separate
#print axioms JsProof.Test262.IteratorConcatArrays.observed
#print axioms JsProof.Test262.IteratorConcatArrays.visited
#print axioms JsProof.Test262.IteratorConcatArrays.Visited.unique
#print axioms JsProof.Test262.IteratorConcatArrays.array_iterator
#print axioms JsProof.Test262.IteratorConcatArrays.captured
#print axioms JsProof.Test262.IteratorConcatArrays.invoked
#print axioms JsProof.Test262.IteratorConcatArrays.counting_order
#print axioms JsProof.Test262.IteratorConcatArrays.written
#print axioms JsProof.Test262.IteratorConcatArrays.recorded
#print axioms JsProof.Test262.IteratorConcatArrays.getter_increments
#print axioms JsProof.Test262.IteratorConcatArrays.observed_accesses
#print axioms JsProof.Test262.IteratorConcatArrays.run_iff
#print axioms JsProof.Test262.IteratorConcatArrays.Complete.unique
#print axioms JsProof.Test262.IteratorConcatArrays.accept_iff
#print axioms JsProof.Test262.IteratorConcatArrays.passBoth
#print axioms JsProof.Test262.IteratorConcatArrays.lexAll
#print axioms JsProof.Test262.IteratorConcatArrays.parse
#print axioms JsProof.Test262.IteratorConcatArrays.Program.both
#print axioms JsProof.Test262.IteratorConcatArrays.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem one_ok : accepted "let array=[5n];let iterator=Iterator.concat(array);for(let i=0;i<array.length;i++){let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,array[i]);}let iterResult=iterator.next();assert.sameValue(iterResult.done,true);assert.sameValue(iterResult.value,undefined);" Program.both = true :=
  by kernel_rfl

theorem many_ok : accepted "let iterables=[[],[false],[7],[]];let iterator=Iterator.concat(...iterables);let array=[].concat(...iterables);for(let i=0;i<array.length;i++){let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,array[i]);}let iterResult=iterator.next();assert.sameValue(iterResult.done,true);assert.sameValue(iterResult.value,undefined);" Program.both = true :=
  by kernel_rfl

theorem empty_outer : accepted "let iterables=[];let iterator=Iterator.concat(...iterables);let array=[].concat(...iterables);for(let i=0;i<array.length;i++){let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,array[i]);}let iterResult=iterator.next();assert.sameValue(iterResult.done,true);assert.sameValue(iterResult.value,undefined);" Program.both = true :=
  by kernel_rfl

theorem wrong_end : accepted "let array=[5n];let iterator=Iterator.concat(array);for(let i=0;i<array.length;i++){let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,array[i]);}let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,undefined);" Program.both = false :=
  by kernel_rfl

theorem lost_spread : accepted "let iterables=[[],[false],[7],[]];let iterator=Iterator.concat(iterables);let array=[].concat(...iterables);for(let i=0;i<array.length;i++){let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,array[i]);}let iterResult=iterator.next();assert.sameValue(iterResult.done,true);assert.sameValue(iterResult.value,undefined);" Program.both = false :=
  by kernel_rfl

theorem count_ok : accepted "let iteratorGets=4;let iteratorCalls=2;let array=['a',3];class CountingIterable {get [Symbol.iterator](){++iteratorGets; return function(){++iteratorCalls; return array[Symbol.iterator]();};}}let iterable=new CountingIterable();assert.sameValue(iteratorGets,4);assert.sameValue(iteratorCalls,2);let iter=Iterator.concat(iterable);assert.sameValue(iteratorGets,5);assert.sameValue(iteratorCalls,2);let result=[...iter];assert.sameValue(iteratorGets,5);assert.sameValue(iteratorCalls,3);assert.compareArray(result,array);" Program.helpers = true :=
  by kernel_rfl

theorem early_call : accepted "let iteratorGets=4;let iteratorCalls=2;let array=['a',3];class CountingIterable {get [Symbol.iterator](){++iteratorGets; return function(){++iteratorCalls; return array[Symbol.iterator]();};}}let iterable=new CountingIterable();assert.sameValue(iteratorGets,4);assert.sameValue(iteratorCalls,2);let iter=Iterator.concat(iterable);assert.sameValue(iteratorGets,5);assert.sameValue(iteratorCalls,3);let result=[...iter];assert.sameValue(iteratorGets,5);assert.sameValue(iteratorCalls,3);assert.compareArray(result,array);" Program.helpers = false :=
  by kernel_rfl

theorem done_skips_value : accepted "let valueAccesses=8;let iter={[Symbol.iterator](){return {next(){return {get value(){++valueAccesses;},done:true,};},};}};Array.from(Iterator.concat(iter,iter));assert.sameValue(valueAccesses,8,'should be unchanged');" Program.both = true :=
  by kernel_rfl

theorem wrong_count : accepted "let valueAccesses=8;let iter={[Symbol.iterator](){return {next(){return {get value(){++valueAccesses;},done:true,};},};}};Array.from(Iterator.concat(iter,iter));assert.sameValue(valueAccesses,9,'should be unchanged');" Program.both = false :=
  by kernel_rfl

theorem order_ok : accepted "let calledIterator=[];let iterable1={[Symbol.iterator](){calledIterator.push(6);return [8][Symbol.iterator]();}};let iterable2={[Symbol.iterator](){calledIterator.push(7);return [9][Symbol.iterator]();}};let iterator=Iterator.concat(iterable1,iterable2);assert.compareArray(calledIterator,[]);let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,8);assert.compareArray(calledIterator,[6]);iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,9);assert.compareArray(calledIterator,[6,7]);" Program.helpers = true :=
  by kernel_rfl

theorem opened_early : accepted "let calledIterator=[];let iterable1={[Symbol.iterator](){calledIterator.push(6);return [8][Symbol.iterator]();}};let iterable2={[Symbol.iterator](){calledIterator.push(7);return [9][Symbol.iterator]();}};let iterator=Iterator.concat(iterable1,iterable2);assert.compareArray(calledIterator,[]);let iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,8);assert.compareArray(calledIterator,[6,7]);iterResult=iterator.next();assert.sameValue(iterResult.done,false);assert.sameValue(iterResult.value,9);assert.compareArray(calledIterator,[6,7]);" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.IteratorConcatArrays

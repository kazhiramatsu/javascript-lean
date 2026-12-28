import Test262IteratorLimit
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorLimit.joined
#print axioms JsProof.Test262.IteratorLimit.started
#print axioms JsProof.Test262.IteratorLimit.nested
#print axioms JsProof.Test262.IteratorLimit.stored
#print axioms JsProof.Test262.IteratorLimit.pushed
#print axioms JsProof.Test262.IteratorLimit.captured
#print axioms JsProof.Test262.IteratorLimit.increment
#print axioms JsProof.Test262.IteratorLimit.constructed
#print axioms JsProof.Test262.IteratorLimit.observed
#print axioms JsProof.Test262.IteratorLimit.collected
#print axioms JsProof.Test262.IteratorLimit.trial_iff
#print axioms JsProof.Test262.IteratorLimit.steps_iff
#print axioms JsProof.Test262.IteratorLimit.run_iff
#print axioms JsProof.Test262.IteratorLimit.Complete.unique
#print axioms JsProof.Test262.IteratorLimit.accept_iff
#print axioms JsProof.Test262.IteratorLimit.passBoth
#print axioms JsProof.Test262.IteratorLimit.lexAll
#print axioms JsProof.Test262.IteratorLimit.parse
#print axioms JsProof.Test262.IteratorLimit.Program.both
#print axioms JsProof.Test262.IteratorLimit.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem value_method : accepted "function*g(){yield 5;yield 9;}{let iterator=g();let {value,done}=iterator.drop({valueOf:function(){return 1;}}).next();assert.sameValue(value,9);assert.sameValue(done,false);}" Program.both = true :=
  by kernel_rfl

theorem nested_arrays : accepted "function*g(){yield 5;yield 9;}{let iterator=g();let {value,done}=iterator.drop([]).drop([1]).next();assert.sameValue(value,9);assert.sameValue(done,false);}" Program.both = true :=
  by kernel_rfl

theorem array_empty : accepted "function*g(){yield 5;yield 9;}assert.compareArray(Array.from(g().take([])),[]);" Program.helpers = true :=
  by kernel_rfl

theorem from_text : accepted "function*g(){yield 5;yield 9;}assert.compareArray(Array.from(g().take({toString:function(){return '2';},})),[5,9]);" Program.helpers = true :=
  by kernel_rfl

theorem invalid_text : accepted "function*g(){yield 5;yield 9;}assert.compareArray(Array.from(g().take({toString:function(){return 'not-a-number';},})),[]);" Program.helpers = false :=
  by kernel_rfl

theorem wrong_precedence : accepted "function*g(){yield 5;yield 9;}{let iterator=g();let {value,done}=iterator.drop([]).drop([1]).next();assert.sameValue(value,5);assert.sameValue(done,false);}" Program.both = false :=
  by kernel_rfl

theorem line_break : accepted "function*g(){yield 5;yield 9;}{let iterator=g();let {value,done}=iterator.drop({valueOf:function(){return\n1;}}).next();assert.sameValue(value,9);assert.sameValue(done,false);}" Program.both = false :=
  by kernel_rfl

theorem getters : accepted "let valueGets=[];class TestIterator extends Iterator{constructor(length){super();this.count=2;this.length=length;}next(){let n=++this.count;if(n>this.length){return {done:true,value:undefined,};}return {done:false,get value(){valueGets.push(n);return n;},};}}let iterator=new TestIterator(4).drop(1);assert.compareArray(valueGets,[]);let result=iterator.next();assert.sameValue(result.value,4);assert.sameValue(result.done,false);assert.compareArray(valueGets,[4]);valueGets=[];iterator=new TestIterator(3).drop(1);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.compareArray(valueGets,[]);" Program.helpers = true :=
  by kernel_rfl

theorem wrong_log : accepted "let valueGets=[];class TestIterator extends Iterator{constructor(length){super();this.count=2;this.length=length;}next(){let n=++this.count;if(n>this.length){return {done:true,value:undefined,};}return {done:false,get value(){valueGets.push(n);return n;},};}}let iterator=new TestIterator(4).drop(1);assert.compareArray(valueGets,[]);let result=iterator.next();assert.sameValue(result.value,4);assert.sameValue(result.done,false);assert.compareArray(valueGets,[3,4]);valueGets=[];iterator=new TestIterator(3).drop(1);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.compareArray(valueGets,[]);" Program.helpers = false :=
  by kernel_rfl

theorem wrong_helper : accepted "let valueGets=[];class TestIterator extends Iterator{constructor(length){super();this.count=2;this.length=length;}next(){let n=++this.count;if(n>this.length){return {done:true,value:undefined,};}return {done:false,get value(){valueGets.push(n);return n;},};}}let iterator=new TestIterator(4).drop(1);assert.compareArray(valueGets,[]);let result=iterator.next();assert.sameValue(result.value,4);assert.sameValue(result.done,false);assert.compareArray(valueGets,[4]);valueGets=[];iterator=new TestIterator(3).drop(1);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.compareArray(valueGets,[]);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorLimit

import Test262IteratorResume
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.open_direct_iff
#print axioms JsProof.Objects.Iteration.flattenable_iff
#print axioms JsProof.Objects.Iteration.plain_fallback
#print axioms JsProof.Objects.Iteration.iterable_supplied
#print axioms JsProof.Objects.Iteration.primitive_string_rejected
#print axioms JsProof.Objects.Iteration.Helper.pair_iff
#print axioms JsProof.Objects.Iteration.Helper.inner_throw_dominates
#print axioms JsProof.Objects.Iteration.Helper.resume_iff
#print axioms JsProof.Objects.Iteration.Helper.Resumed.unique
#print axioms JsProof.Objects.Iteration.Helper.immediate_sound
#print axioms JsProof.Objects.Iteration.Helper.reenter_before
#print axioms JsProof.Objects.Iteration.Helper.reenter_after
#print axioms JsProof.Objects.Iteration.Helper.completed_once
#print axioms JsProof.Objects.Iteration.Helper.completed_stays
#print axioms JsProof.Objects.Iteration.Helper.finish_closes
#print axioms JsProof.Objects.Iteration.Helper.returned_completed
#print axioms JsProof.Objects.Iteration.Helper.abrupt_completes
#print axioms JsProof.Objects.Iteration.Helper.tick_iff
#print axioms JsProof.Objects.Iteration.Helper.Reaches.run
#print axioms JsProof.Objects.Iteration.Helper.drive_iff
#print axioms JsProof.Objects.Iteration.Helper.drive_monotone
#print axioms JsProof.Objects.Iteration.Helper.Reaches.unique
#print axioms JsProof.Objects.Iteration.Helper.body_failure
#print axioms JsProof.Objects.Iteration.Helper.no_outer_close
#print axioms JsProof.Objects.Iteration.Helper.close_outer_only
#print axioms JsProof.Test262.IteratorResume.validated_iff
#print axioms JsProof.Test262.IteratorResume.read_result
#print axioms JsProof.Test262.IteratorResume.reentered
#print axioms JsProof.Test262.IteratorResume.nested_observed
#print axioms JsProof.Test262.IteratorResume.close_nested
#print axioms JsProof.Test262.IteratorResume.plain_return
#print axioms JsProof.Test262.IteratorResume.launch_sound
#print axioms JsProof.Test262.IteratorResume.prepare_sound
#print axioms JsProof.Test262.IteratorResume.Prepared.fresh
#print axioms JsProof.Test262.IteratorResume.work_derivation
#print axioms JsProof.Test262.IteratorResume.work_monotone
#print axioms JsProof.Test262.IteratorResume.call_iff
#print axioms JsProof.Test262.IteratorResume.Called.completed
#print axioms JsProof.Test262.IteratorResume.Called.stable
#print axioms JsProof.Test262.IteratorResume.step_iff
#print axioms JsProof.Test262.IteratorResume.steps_iff
#print axioms JsProof.Test262.IteratorResume.Steps.unique
#print axioms JsProof.Test262.IteratorResume.check
#print axioms JsProof.Test262.IteratorResume.passBoth
#print axioms JsProof.Test262.IteratorResume.lexAll
#print axioms JsProof.Test262.IteratorResume.parse
#print axioms JsProof.Test262.IteratorResume.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem doneBeforeClose : accepted "var returnCallCount=0;var underlying={next(){return {value:5,done:false};},return(){returnCallCount+=1;var result=it.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);return {};}};var it=Iterator.prototype.take.call(underlying,4);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);var result=it.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true :=
  by kernel_rfl

theorem notTwice : accepted "var returnCallCount=0;var underlying={next(){return {value:5,done:false};},return(){returnCallCount+=1;var result=it.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);return {};}};var it=Iterator.prototype.take.call(underlying,4);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,2);var result=it.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl

theorem notYetRunning : accepted "var returnCallCount=0;var underlying={next(){return {value:5,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.next();});return {};}};var it=Iterator.prototype.take.call(underlying,4);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);var result=it.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl

theorem yieldBeforeClose : accepted "var returnCallCount=0;var underlying={next(){return {value:5,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.return();});return {};}};var it=Iterator.prototype.map.call(underlying,function(v){return v;});var result=it.next();assert.sameValue(result.value,5);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true :=
  by kernel_rfl

theorem notCompleted : accepted "var returnCallCount=0;var underlying={next(){return {value:5,done:false};},return(){returnCallCount+=1;var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);return {};}};var it=Iterator.prototype.map.call(underlying,function(v){return v;});var result=it.next();assert.sameValue(result.value,5);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl

theorem nestedInner : accepted "var returnCallCount=0;var underlying={next(){return {value:7,done:false};}};var inner={next(){return {value:8,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.next();});return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(){return inner;});var result=it.next();assert.sameValue(result.value,8);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true :=
  by kernel_rfl

theorem nestedOuter : accepted "var returnCallCount=0;var underlying={next(){return {value:7,done:false};}};var inner={next(){return {value:8,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.next();});return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(){return inner;});var result=it.next();assert.sameValue(result.value,7);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl

theorem singleton : accepted "var returnCallCount=0;var underlying={next(){return {value:2,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.next();});return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(v){return [v];});var result=it.next();assert.sameValue(result.value,2);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true :=
  by kernel_rfl

theorem missingArray : accepted "var returnCallCount=0;var underlying={next(){return {value:2,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.next();});return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(v){return v;});var result=it.next();assert.sameValue(result.value,2);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl

theorem alreadyRunning : accepted "var enterCount=0;class TestIterator extends Iterator{next(){enterCount++;iter.next();return {done:false};}}var iter=new TestIterator().drop(3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(enterCount,1);" = true :=
  by kernel_rfl

theorem newline : accepted "var enterCount=0;class TestIterator extends Iterator{next(){enterCount\n++;iter.next();return {done:false};}}var iter=new TestIterator().drop(3);assert.throws(TypeError,function(){iter.next();});assert.sameValue(enterCount,1);" = false :=
  by kernel_rfl

theorem mapperBusy : accepted "var loopCount=0;function* g(){while(true){loopCount++;yield;}}var enterCount=0;function mapper(){enterCount++;iter.next();}var iter=g().filter(mapper);assert.throws(TypeError,function(){iter.next();});assert.sameValue(loopCount,1);assert.sameValue(enterCount,1);" = true :=
  by kernel_rfl

theorem noDoubleStep : accepted "var loopCount=0;function* g(){while(true){loopCount++;yield;}}var enterCount=0;function mapper(){enterCount++;iter.next();}var iter=g().filter(mapper);assert.throws(TypeError,function(){iter.next();});assert.sameValue(loopCount,2);assert.sameValue(enterCount,1);" = false :=
  by kernel_rfl

theorem innerReturnOnly : accepted "var returnCallCount=0;var underlying={next(){return {value:7,done:false};}};var inner={next(){return {value:8,done:false};},return(){returnCallCount+=1;return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(){return inner;});var result=it.next();assert.sameValue(result.value,8);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true :=
  by kernel_rfl

theorem bothMethods : accepted "var returnCallCount=0;var underlying={next(){return {value:7,done:false};},return(){returnCallCount+=1;return {};}};var inner={next(){return {value:8,done:false};},return(){returnCallCount+=1;return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(){return inner;});var result=it.next();assert.sameValue(result.value,8);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,2);" = true :=
  by kernel_rfl

theorem countsBoth : accepted "var returnCallCount=0;var underlying={next(){return {value:7,done:false};},return(){returnCallCount+=1;return {};}};var inner={next(){return {value:8,done:false};},return(){returnCallCount+=1;return {};}};var it=Iterator.prototype.flatMap.call(underlying,function(){return inner;});var result=it.next();assert.sameValue(result.value,8);assert.sameValue(result.done,false);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorResume

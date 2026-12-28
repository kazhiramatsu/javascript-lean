import Test262IteratorConcatSteps
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Concat.failed_finish
#print axioms JsProof.Objects.Iteration.Concat.after_failure
#print axioms JsProof.Objects.Iteration.Concat.later
#print axioms JsProof.Objects.Iteration.Concat.later_pair
#print axioms JsProof.Test262.IteratorConcatSteps.written
#print axioms JsProof.Test262.IteratorConcatSteps.captures
#print axioms JsProof.Test262.IteratorConcatSteps.before_step
#print axioms JsProof.Test262.IteratorConcatSteps.bind_phase
#print axioms JsProof.Test262.IteratorConcatSteps.failed
#print axioms JsProof.Test262.IteratorConcatSteps.counted_value
#print axioms JsProof.Test262.IteratorConcatSteps.reads
#print axioms JsProof.Test262.IteratorConcatSteps.results
#print axioms JsProof.Test262.IteratorConcatSteps.no_restart
#print axioms JsProof.Test262.IteratorConcatSteps.one_of
#print axioms JsProof.Test262.IteratorConcatSteps.no_call
#print axioms JsProof.Test262.IteratorConcatSteps.no_forwarding
#print axioms JsProof.Test262.IteratorConcatSteps.exercised
#print axioms JsProof.Test262.IteratorConcatSteps.run_iff
#print axioms JsProof.Test262.IteratorConcatSteps.check_iff
#print axioms JsProof.Test262.IteratorConcatSteps.Passed.unique
#print axioms JsProof.Test262.IteratorConcatSteps.passBoth
#print axioms JsProof.Test262.IteratorConcatSteps.lexAll
#print axioms JsProof.Test262.IteratorConcatSteps.parse
#print axioms JsProof.Test262.IteratorConcatSteps.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem two_failures : accepted "let returnCalls=4;function concatWithStep(next){return Iterator.concat({[Symbol.iterator](){return {next,return(){++returnCalls;return {};}};}});}const iteratorWithThrowingNext=concatWithStep(function(){throw new Error();});assert.throws(Error,function(){iteratorWithThrowingNext.next();});assert.sameValue(returnCalls,4);const iteratorWithNonObjectResult=concatWithStep(function(){return 9;});assert.throws(TypeError,function(){iteratorWithNonObjectResult.next();});assert.sameValue(returnCalls,4);" = true :=
  by kernel_rfl

theorem null_and_missing : accepted "function concatWithIterator(testIterator){return Iterator.concat({[Symbol.iterator](){return testIterator;}});}function next(){return {done:false,value:null};}const iteratorWithNullReturn=concatWithIterator({next,return:null});iteratorWithNullReturn.next();const resultWithNullReturn=iteratorWithNullReturn.return();assert.sameValue(resultWithNullReturn.done,true);assert.sameValue(resultWithNullReturn.value,undefined);const iteratorWithoutReturn=concatWithIterator({next});iteratorWithoutReturn.next();const resultWithoutReturn=iteratorWithoutReturn.return();assert.sameValue(resultWithoutReturn.done,true);assert.sameValue(resultWithoutReturn.value,undefined);" = true :=
  by kernel_rfl

theorem getter_failure : accepted "function concatWithStep(next){const calls={nextCalls:6,returnCalls:3,openCalls:1};const iterable={[Symbol.iterator](){return {next(){++calls.nextCalls;return next();},return(){++calls.returnCalls;return {};}};}};const laterIterable={[Symbol.iterator](){++calls.openCalls;return {next(){return {done:true,value:false};}};}};return {calls,iterator:Iterator.concat(iterable,laterIterable)};}function assertCompleted(concat){const resultAfterThrow=concat.iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);assert.sameValue(concat.calls.nextCalls,7);assert.sameValue(concat.calls.openCalls,1);const returnCallsBefore=concat.calls.returnCalls;const resultAfterReturn=concat.iterator.return();assert.sameValue(resultAfterReturn.done,true);assert.sameValue(resultAfterReturn.value,undefined);assert.sameValue(concat.calls.returnCalls,returnCallsBefore);}const concatWithThrowingValueGetter=concatWithStep(function(){return {done:false,get value(){throw new Error();}};});assert.throws(Error,function(){concatWithThrowingValueGetter.iterator.next();});assertCompleted(concatWithThrowingValueGetter);" = true :=
  by kernel_rfl

theorem done_failure : accepted "function concatWithStep(next){const calls={nextCalls:6,returnCalls:3,openCalls:1};const iterable={[Symbol.iterator](){return {next(){++calls.nextCalls;return next();},return(){++calls.returnCalls;return {};}};}};const laterIterable={[Symbol.iterator](){++calls.openCalls;return {next(){return {done:true,value:false};}};}};return {calls,iterator:Iterator.concat(iterable,laterIterable)};}function assertCompleted(concat){const resultAfterThrow=concat.iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);assert.sameValue(concat.calls.nextCalls,7);assert.sameValue(concat.calls.openCalls,1);const returnCallsBefore=concat.calls.returnCalls;const resultAfterReturn=concat.iterator.return();assert.sameValue(resultAfterReturn.done,true);assert.sameValue(resultAfterReturn.value,undefined);assert.sameValue(concat.calls.returnCalls,returnCallsBefore);}const concatWithThrowingDoneGetter=concatWithStep(function(){return {get done(){throw new Error();},value:42};});assert.throws(Error,function(){concatWithThrowingDoneGetter.iterator.next();});assertCompleted(concatWithThrowingDoneGetter);" = true :=
  by kernel_rfl

theorem wrong_class : accepted "let returnCalls=4;function concatWithStep(next){return Iterator.concat({[Symbol.iterator](){return {next,return(){++returnCalls;return {};}};}});}const iteratorWithThrowingNext=concatWithStep(function(){throw new Error();});assert.throws(Error,function(){iteratorWithThrowingNext.next();});assert.sameValue(returnCalls,4);const iteratorWithNonObjectResult=concatWithStep(function(){return 9;});assert.throws(Error,function(){iteratorWithNonObjectResult.next();});assert.sameValue(returnCalls,4);" = false :=
  by kernel_rfl

theorem noncallable : accepted "function concatWithIterator(testIterator){return Iterator.concat({[Symbol.iterator](){return testIterator;}});}function next(){return {done:false,value:null};}const iteratorWithNullReturn=concatWithIterator({next,return:42});iteratorWithNullReturn.next();const resultWithNullReturn=iteratorWithNullReturn.return();assert.sameValue(resultWithNullReturn.done,true);assert.sameValue(resultWithNullReturn.value,undefined);" = false :=
  by kernel_rfl

theorem advanced_again : accepted "function concatWithStep(next){const calls={nextCalls:6,returnCalls:3,openCalls:1};const iterable={[Symbol.iterator](){return {next(){++calls.nextCalls;return next();},return(){++calls.returnCalls;return {};}};}};const laterIterable={[Symbol.iterator](){++calls.openCalls;return {next(){return {done:true,value:false};}};}};return {calls,iterator:Iterator.concat(iterable,laterIterable)};}function assertCompleted(concat){const resultAfterThrow=concat.iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);assert.sameValue(concat.calls.nextCalls,8);assert.sameValue(concat.calls.openCalls,1);const returnCallsBefore=concat.calls.returnCalls;const resultAfterReturn=concat.iterator.return();assert.sameValue(resultAfterReturn.done,true);assert.sameValue(resultAfterReturn.value,undefined);assert.sameValue(concat.calls.returnCalls,returnCallsBefore);}const concatWithThrowingValueGetter=concatWithStep(function(){return {done:false,get value(){throw new Error();}};});assert.throws(Error,function(){concatWithThrowingValueGetter.iterator.next();});assertCompleted(concatWithThrowingValueGetter);" = false :=
  by kernel_rfl

theorem already_done : accepted "function concatWithStep(next){const calls={nextCalls:6,returnCalls:3,openCalls:1};const iterable={[Symbol.iterator](){return {next(){++calls.nextCalls;return next();},return(){++calls.returnCalls;return {};}};}};const laterIterable={[Symbol.iterator](){++calls.openCalls;return {next(){return {done:true,value:false};}};}};return {calls,iterator:Iterator.concat(iterable,laterIterable)};}function assertCompleted(concat){const resultAfterThrow=concat.iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);assert.sameValue(concat.calls.nextCalls,7);assert.sameValue(concat.calls.openCalls,1);const returnCallsBefore=concat.calls.returnCalls;const resultAfterReturn=concat.iterator.return();assert.sameValue(resultAfterReturn.done,true);assert.sameValue(resultAfterReturn.value,undefined);assert.sameValue(concat.calls.returnCalls,returnCallsBefore);}const concatWithThrowingValueGetter=concatWithStep(function(){return {done:true,get value(){throw new Error();}};});assert.throws(Error,function(){concatWithThrowingValueGetter.iterator.next();});assertCompleted(concatWithThrowingValueGetter);" = false :=
  by kernel_rfl

theorem duplicated : accepted "let returnCalls=4;function concatWithStep(next){return Iterator.concat({[Symbol.iterator](){return {next,return(){++returnCalls;return {};}};}});}const iteratorWithThrowingNext=concatWithStep(function(){throw new Error();});assert.throws(Error,function(){iteratorWithThrowingNext.next();});assert.sameValue(returnCalls,4);const iteratorWithThrowingNext=concatWithStep(function(){return 9;});assert.throws(TypeError,function(){iteratorWithThrowingNext.next();});assert.sameValue(returnCalls,4);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorConcatSteps

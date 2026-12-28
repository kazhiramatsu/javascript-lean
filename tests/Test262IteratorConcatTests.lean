import Test262IteratorConcat
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Concat.capture_iff
#print axioms JsProof.Objects.Iteration.Concat.prepare_iff
#print axioms JsProof.Objects.Iteration.Concat.Prepared.unique
#print axioms JsProof.Objects.Iteration.Concat.captured_receiver
#print axioms JsProof.Objects.Iteration.Concat.order
#print axioms JsProof.Objects.Iteration.Concat.first_iff
#print axioms JsProof.Objects.Iteration.Concat.scan_iff
#print axioms JsProof.Objects.Iteration.Concat.advance_iff
#print axioms JsProof.Objects.Iteration.Concat.first_error
#print axioms JsProof.Objects.Iteration.Concat.resume_iff
#print axioms JsProof.Objects.Iteration.Concat.Resumed.unique
#print axioms JsProof.Objects.Iteration.Concat.busy
#print axioms JsProof.Objects.Iteration.Concat.early
#print axioms JsProof.Objects.Iteration.Concat.stopped
#print axioms JsProof.Objects.Iteration.Concat.closed
#print axioms JsProof.Objects.Iteration.Concat.failed_step
#print axioms JsProof.Objects.Iteration.Concat.fresh
#print axioms JsProof.Test262.IteratorConcat.installed_slot
#print axioms JsProof.Test262.IteratorConcat.began
#print axioms JsProof.Test262.IteratorConcat.asked
#print axioms JsProof.Test262.IteratorConcat.after_return
#print axioms JsProof.Test262.IteratorConcat.reentered
#print axioms JsProof.Test262.IteratorConcat.no_arguments
#print axioms JsProof.Test262.IteratorConcat.callback_checked
#print axioms JsProof.Test262.IteratorConcat.assigned
#print axioms JsProof.Test262.IteratorConcat.installed_method
#print axioms JsProof.Test262.IteratorConcat.create_iff
#print axioms JsProof.Test262.IteratorConcat.active
#print axioms JsProof.Test262.IteratorConcat.request_iff
#print axioms JsProof.Test262.IteratorConcat.argument_independent
#print axioms JsProof.Test262.IteratorConcat.throws
#print axioms JsProof.Test262.IteratorConcat.different_iff
#print axioms JsProof.Test262.IteratorConcat.step_iff
#print axioms JsProof.Test262.IteratorConcat.steps_iff
#print axioms JsProof.Test262.IteratorConcat.run_iff
#print axioms JsProof.Test262.IteratorConcat.check_iff
#print axioms JsProof.Test262.IteratorConcat.Passed.unique
#print axioms JsProof.Test262.IteratorConcat.passBoth
#print axioms JsProof.Test262.IteratorConcat.lexAll
#print axioms JsProof.Test262.IteratorConcat.parse
#print axioms JsProof.Test262.IteratorConcat.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem fresh : accepted "let oldIterResult={done:false,value:9};let testIterator={next(){return oldIterResult;}};let iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);let iterResult=iterator.next(4);assert.sameValue(iterResult.value,9);assert.notSameValue(iterResult,oldIterResult);" = true :=
  by kernel_rfl

theorem bad_value : accepted "let oldIterResult={done:false,value:9};let testIterator={next(){return oldIterResult;}};let iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);let iterResult=iterator.next(4);assert.sameValue(iterResult.value,8);assert.notSameValue(iterResult,oldIterResult);" = false :=
  by kernel_rfl

theorem recursed : accepted "let enterCount=4;let testIterator={next(){enterCount++;iterator.next();return {done:false};}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);assert.throws(TypeError,function(){iterator.next();});assert.sameValue(enterCount,5);" = true :=
  by kernel_rfl

theorem line_break : accepted "let enterCount=4;let testIterator={next(){enterCount\n++;iterator.next();return {done:false};}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);assert.throws(TypeError,function(){iterator.next();});assert.sameValue(enterCount,5);" = false :=
  by kernel_rfl

theorem undefined_next : accepted "let testIterator={next(){return null;}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);assert.throws(TypeError,function(){iterator.next();});let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = true :=
  by kernel_rfl

theorem closed : accepted "let returnCalls=1;let testIterator={next(){return {done:false,value:4};},return(){returnCalls++;assert.sameValue(arguments.length,0);return 3;}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);iterator.next();assert.throws(TypeError,function(){iterator.return();});let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);iterator.return('x');assert.sameValue(returnCalls,2);" = true :=
  by kernel_rfl

theorem wrong_arity : accepted "let returnCalls=1;let testIterator={next(){return {done:false,value:4};},return(){returnCalls++;assert.sameValue(arguments.length,1);return 3;}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);iterator.next();assert.throws(TypeError,function(){iterator.return();});let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);iterator.return('x');assert.sameValue(returnCalls,2);" = false :=
  by kernel_rfl

theorem no_getter : accepted "class ReturnCalledError extends Error{} class ValueGetterError extends Error{}let testIterator={next(){return {get value(){throw new ValueGetterError();},done:true,};},return(){throw new ReturnCalledError();}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = true :=
  by kernel_rfl

theorem throws_done : accepted "let testIterator={next(){return {get done(){throw new Test262Error();},value:7};},return(){throw new Error();}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);assert.throws(Test262Error,function(){iterator.next();});let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = true :=
  by kernel_rfl

theorem wrong_class : accepted "let testIterator={next(){return {get done(){throw new Test262Error();},value:7};},return(){throw new Error();}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);assert.throws(Error,function(){iterator.next();});let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = false :=
  by kernel_rfl

theorem reentrant_close : accepted "let enterCount=8;let testIterator={next(){return {done:false};},return(){enterCount++;iterator.return();return {};}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);iterator.next();assert.throws(TypeError,function(){iterator.return();});assert.sameValue(enterCount,9);" = true :=
  by kernel_rfl

theorem early : accepted "let testIterator={next(){throw new Error();},return(){throw new Error();}}\nlet iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);iterator.return(1,2);let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = true :=
  by kernel_rfl

theorem repeated_assignment : accepted "let iterator; iterator=Iterator.concat();iterator.next(1);iterator=Iterator.concat();let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = true :=
  by kernel_rfl

theorem duplicate : accepted "let iterator;let iterator=Iterator.concat();let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = false :=
  by kernel_rfl

theorem missing_semicolon : accepted "class ReturnCalledError extends Error{} class ValueGetterError extends Error{}let testIterator={next(){return {get value(){throw new ValueGetterError();},done:true,};},return(){throw new ReturnCalledError();}} let iterable={[Symbol.iterator](){return testIterator;}};let iterator=Iterator.concat(iterable);let resultAfterThrow=iterator.next();assert.sameValue(resultAfterThrow.done,true);assert.sameValue(resultAfterThrow.value,undefined);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorConcat

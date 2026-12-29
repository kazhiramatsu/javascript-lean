import Test262Reflexivity
import Test262IteratorZip

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZip.Checks
open Objects Values




open Objects.Iteration

def accepted (compare : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify compare)
  | _ => false

example : accepted true "var log=[];var first={next(){log.push('L');return {done:false};},return(){log.push('l');return {};}};var second={next(){log.push('R');return {done:true};},return(){log.push('r');return {};}};var it=Iterator.zip([first,second],{mode:'strict'});assert.throws(TypeError,function(){it.next();});assert.compareArray(log,['L','R','l']);" = true := by kernel_rfl

example : accepted true "var log=[];var first={next(){log.push('L');return {done:false};},return(){log.push('l');return {};}};var second={next(){log.push('R');return {done:true};},return(){log.push('r');return {};}};var it=Iterator.zip([first,second],{mode:'strict'});assert.throws(TypeError,function(){it.next();});assert.compareArray(log,['L','R','r']);" = false := by kernel_rfl

example : accepted true "function ExpectedError(){}var log=[];var first={next(){log.push('A');return {done:false};},return(){log.push('a');throw new Test262Error();}};var second={next(){log.push('B');return {done:false};},return(){assert.sameValue(this,second);assert.sameValue(arguments.length,0);log.push('b');throw new ExpectedError();}};var it=Iterator.zipKeyed({first,second});it.next();assert.throws(ExpectedError,function(){it.return();});assert.compareArray(log,['A','B','b','a']);" = true := by kernel_rfl

example : accepted true "function ExpectedError(){}var log=[];var first={next(){log.push('A');return {done:false};},return(){log.push('a');throw new Test262Error();}};var second={next(){log.push('B');return {done:false};},return(){assert.sameValue(this,second);assert.sameValue(arguments.length,0);log.push('b');throw new ExpectedError();}};var it=Iterator.zipKeyed({first,second});it.next();assert.throws(Test262Error,function(){it.return();});assert.compareArray(log,['A','B','b','a']);" = false := by kernel_rfl

example : accepted false "var returnCallCount=0;var underlying={next(){return {value:19,done:false};},return(){returnCallCount+=1;assert.throws(TypeError,function(){it.return();});return {};}};var it=Iterator.zipKeyed({a:underlying});var result=it.next();assert.sameValue(result.value.a,19);assert.sameValue(result.done,false);assert.sameValue(returnCallCount,0);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = true := by kernel_rfl

example : accepted false "var returnCallCount=0;var underlying={next(){return {value:19,done:false};},return(){returnCallCount+ =1;assert.throws(TypeError,function(){it.return();});return {};}};var it=Iterator.zipKeyed({a:underlying});var result=it.next();assert.sameValue(result.value.a,19);assert.sameValue(result.done,false);assert.sameValue(returnCallCount,0);var result=it.return();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);assert.sameValue(returnCallCount,1);" = false := by kernel_rfl

example : accepted true "var log=[];function makeIter(name,length){var count=0;return {next(){count++;log.push('call '+name+' next');return {done:count>length};},return(){log.push('unexpected call '+name+' return');}};}var it=Iterator.zip([makeIter('z',2),makeIter('b',2),makeIter('q',2)],{mode:'strict'});it.next();it.next();log.length=0;var result=it.next();assert.sameValue(result.done,true);assert.compareArray(log,['call z next','call b next','call q next']);" = true := by kernel_rfl

#print axioms JsProof.Objects.Iteration.Zip.first_failure
#print axioms JsProof.Objects.Iteration.Zip.Probed.complete
#print axioms JsProof.Objects.Iteration.Zip.yielded
#print axioms JsProof.Objects.Iteration.Zip.Columns.sublist
#print axioms JsProof.Objects.Iteration.Zip.keyed_order
#print axioms JsProof.Objects.Iteration.Zip.resume_iff
#print axioms JsProof.Objects.Iteration.Zip.collect_iff
#print axioms JsProof.Objects.Iteration.Zip.padding_live
#print axioms JsProof.Objects.Iteration.Zip.keyed_failure
#print axioms JsProof.Test262.IteratorZip.passBoth
end JsProof.Test262.IteratorZip.Checks

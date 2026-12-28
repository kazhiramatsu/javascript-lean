import Test262IteratorArguments
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorArguments.arity_iff
#print axioms JsProof.Test262.IteratorArguments.no_arguments
#print axioms JsProof.Test262.IteratorArguments.next_checked
#print axioms JsProof.Test262.IteratorArguments.close_checked
#print axioms JsProof.Test262.IteratorArguments.invoked
#print axioms JsProof.Test262.IteratorArguments.next_args
#print axioms JsProof.Test262.IteratorArguments.return_args
#print axioms JsProof.Test262.IteratorArguments.launch_iff
#print axioms JsProof.Test262.IteratorArguments.extras
#print axioms JsProof.Test262.IteratorArguments.request_iff
#print axioms JsProof.Test262.IteratorArguments.step_iff
#print axioms JsProof.Test262.IteratorArguments.steps_iff
#print axioms JsProof.Test262.IteratorArguments.run_iff
#print axioms JsProof.Test262.IteratorArguments.check_iff
#print axioms JsProof.Test262.IteratorArguments.Passed.unique
#print axioms JsProof.Test262.IteratorArguments.passBoth
#print axioms JsProof.Test262.IteratorArguments.lexAll
#print axioms JsProof.Test262.IteratorArguments.parse
#print axioms JsProof.Test262.IteratorArguments.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem ignoreExtra : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,0);return {done:false,value:++counter};}};var it=Iterator.prototype.map.call(underlying,function(v){return v;});assert.sameValue(it.next(null,'a').value,5);assert.sameValue(counter,5);" = true :=
  by kernel_rfl

theorem skip : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,0);return {done:false,value:++counter};}};var it=Iterator.prototype.drop.call(underlying,2);assert.sameValue(it.next(true).value,7);assert.sameValue(counter,7);" = true :=
  by kernel_rfl

theorem returnOnlyOnce : accepted "var counter=4;var underlying={next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);counter+=1;return {};}};var it=Iterator.prototype.take.call(underlying,2);it.return(4,8);it.return();assert.sameValue(counter,5);" = true :=
  by kernel_rfl

theorem named : accepted "var counter=4;var underlying={next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);counter+=1;return {};}};function truePredicate(){return true;}{var it=Iterator.prototype.filter.call(underlying,truePredicate);it.return(9);}{var it=Iterator.prototype.filter.call(underlying,truePredicate);it.next();it.return(false);}assert.sameValue(counter,6);" = true :=
  by kernel_rfl

theorem nestedNext : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,0);return {done:false,value:++counter};}};var innerCounter=0;var inner={[Symbol.iterator](){return this;},next(){assert.sameValue(arguments.length,0);return {done:false,value:++innerCounter};}};function mapToInner(){return inner;}var it=Iterator.prototype.flatMap.call(underlying,mapToInner);assert.sameValue(it.next(1,2).value,1);assert.sameValue(counter,5);assert.sameValue(innerCounter,1);" = true :=
  by kernel_rfl

theorem nestedReturn : accepted "var counter=4;var underlying={next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);counter+=1;return {};}};var innerCounter=0;var inner={[Symbol.iterator](){return this;},next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);innerCounter+=1;return {};}};function mapToInner(){return inner;}var it=Iterator.prototype.flatMap.call(underlying,mapToInner);it.next();it.return(1,2);assert.sameValue(innerCounter,1);assert.sameValue(counter,5);" = true :=
  by kernel_rfl

theorem innerUnentered : accepted "var counter=4;var underlying={next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);counter+=1;return {};}};var innerCounter=0;var inner={[Symbol.iterator](){return this;},next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);innerCounter+=1;return {};}};function mapToInner(){return inner;}var it=Iterator.prototype.flatMap.call(underlying,mapToInner);it.return(2);assert.sameValue(innerCounter,0);assert.sameValue(counter,5);" = true :=
  by kernel_rfl

theorem wrongArity : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,1);return {done:false,value:++counter};}};var it=Iterator.prototype.map.call(underlying,function(v){return v;});it.next(9);" = false :=
  by kernel_rfl

theorem wrongInnerClose : accepted "var counter=4;var underlying={next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,0);counter+=1;return {};}};var innerCounter=0;var inner={[Symbol.iterator](){return this;},next(){return {done:false,value:7};},return(){assert.sameValue(arguments.length,2);innerCounter+=1;return {};}};function mapToInner(){return inner;}var it=Iterator.prototype.flatMap.call(underlying,mapToInner);it.next();it.return(1,2);" = false :=
  by kernel_rfl

theorem ungrounded : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,0);return {done:false,value:++counter};}};function mapToInner(){return inner;}var it=Iterator.prototype.flatMap.call(underlying,mapToInner);it.next();" = false :=
  by kernel_rfl

theorem extraSideEffect : accepted "var counter=4;var underlying={next(){assert.sameValue(arguments.length,0);return {done:false,value:++counter};}};var it=Iterator.prototype.map.call(underlying,function(v){return v;});it.next(++counter);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorArguments

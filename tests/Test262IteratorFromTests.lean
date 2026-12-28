import Test262IteratorFrom
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFrom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.From.text_iff
#print axioms JsProof.Objects.Iteration.From.obtained_iff
#print axioms JsProof.Objects.Iteration.From.get_string
#print axioms JsProof.Objects.Iteration.From.exposed_iff
#print axioms JsProof.Objects.Iteration.From.preserves
#print axioms JsProof.Objects.Iteration.From.run_iff
#print axioms JsProof.Objects.Iteration.From.apply_iff
#print axioms JsProof.Objects.Iteration.From.unbranded
#print axioms JsProof.Objects.Iteration.From.direct_next
#print axioms JsProof.Objects.Iteration.From.direct_return
#print axioms JsProof.Objects.Iteration.From.missing_return
#print axioms JsProof.Objects.Iteration.From.next_no_get
#print axioms JsProof.Test262.IteratorFrom.prototype_slots
#print axioms JsProof.Test262.IteratorFrom.text_values
#print axioms JsProof.Test262.IteratorFrom.reported
#print axioms JsProof.Test262.IteratorFrom.dispatched
#print axioms JsProof.Test262.IteratorFrom.converted
#print axioms JsProof.Test262.IteratorFrom.made
#print axioms JsProof.Test262.IteratorFrom.no_forward
#print axioms JsProof.Test262.IteratorFrom.bad_receiver
#print axioms JsProof.Test262.IteratorFrom.requested
#print axioms JsProof.Test262.IteratorFrom.wrapped_step
#print axioms JsProof.Test262.IteratorFrom.arrayFrom_iff
#print axioms JsProof.Test262.IteratorFrom.compared
#print axioms JsProof.Test262.IteratorFrom.collected
#print axioms JsProof.Test262.IteratorFrom.each_iff
#print axioms JsProof.Test262.IteratorFrom.converted_input
#print axioms JsProof.Test262.IteratorFrom.compared_input
#print axioms JsProof.Test262.IteratorFrom.receiver_ignored
#print axioms JsProof.Test262.IteratorFrom.failure_is_observed
#print axioms JsProof.Test262.IteratorFrom.threw
#print axioms JsProof.Test262.IteratorFrom.snapshots
#print axioms JsProof.Test262.IteratorFrom.missing_result
#print axioms JsProof.Test262.IteratorFrom.arity_checks
#print axioms JsProof.Test262.IteratorFrom.through_checks
#print axioms JsProof.Test262.IteratorFrom.exact_result
#print axioms JsProof.Test262.IteratorFrom.run_iff
#print axioms JsProof.Test262.IteratorFrom.Complete.unique
#print axioms JsProof.Test262.IteratorFrom.accept_iff
#print axioms JsProof.Test262.IteratorFrom.passBoth
#print axioms JsProof.Test262.IteratorFrom.lexAll
#print axioms JsProof.Test262.IteratorFrom.parse
#print axioms JsProof.Test262.IteratorFrom.Program.both
#print axioms JsProof.Test262.IteratorFrom.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem getterCaptured : accepted "let nextGets=1;let nextCalls=4;class CountingIterator{get next(){++nextGets;let iter=(function*(){yield 5;})();return function(){++nextCalls;return iter.next();};}}let iterator=new CountingIterator();assert.sameValue(nextGets,1);assert.sameValue(nextCalls,4,'seen');iterator=Iterator.from(iterator);assert.sameValue(nextGets,2);assert.sameValue(nextCalls,4,'seen');iterator.toArray();assert.sameValue(nextGets,2);assert.sameValue(nextCalls,6,'seen');" Program.both = true :=
  by kernel_rfl

theorem earlyRead : accepted "let nextGets=1;let nextCalls=4;class CountingIterator{get next(){++nextGets;let iter=(function*(){yield 5;})();return function(){++nextCalls;return iter.next();};}}let iterator=new CountingIterator();assert.sameValue(nextGets,1);assert.sameValue(nextCalls,5,'seen');iterator=Iterator.from(iterator);assert.sameValue(nextGets,2);assert.sameValue(nextCalls,4,'seen');iterator.toArray();assert.sameValue(nextGets,2);assert.sameValue(nextCalls,6,'seen');" Program.both = false :=
  by kernel_rfl

theorem rejectsNull : accepted "assert.throws(TypeError,function(){Iterator.from(null);});Iterator.from('x');" Program.both = true :=
  by kernel_rfl

theorem acceptedString : accepted "assert.throws(TypeError,function(){Iterator.from('x');});" Program.both = false :=
  by kernel_rfl

theorem symbolThrows : accepted "Iterator.from(Symbol());" Program.both = false :=
  by kernel_rfl

theorem reuse : accepted "function* g(){yield 8;yield 2;}Iterator.from(g());Iterator.from.call(true,g());" Program.both = true :=
  by kernel_rfl

theorem delegate : accepted "function* g(){yield 8;yield 2;}let n=g();let iter={next(){return n.next();},};assert.compareArray(Array.from(Iterator.from(iter)),[8,2]);" Program.helpers = true :=
  by kernel_rfl

theorem fallbackNull : accepted "function* g(){yield 8;yield 2;}let iter=(function(){let n=g();return {[Symbol.iterator]:false,next:()=>n.next(),};})();assert.throws(TypeError,function(){Iterator.from(iter);});iter=(function(){let n=g();return {[Symbol.iterator]:null,next:()=>n.next(),};})();assert.compareArray(Array.from(Iterator.from(iter)),[8,2]);" Program.helpers = true :=
  by kernel_rfl

theorem badFallback : accepted "function* g(){yield 8;yield 2;}let iter=(function(){let n=g();return {[Symbol.iterator]:null,next:()=>n.next(),};})();assert.throws(TypeError,function(){Iterator.from(iter);});iter=(function(){let n=g();return {[Symbol.iterator]:true,next:()=>n.next(),};})();assert.compareArray(Array.from(Iterator.from(iter)),[8,2]);" Program.helpers = false :=
  by kernel_rfl

theorem extraArguments : accepted "let nextArgs;let returnArgs;let iter={next(){nextArgs=arguments.length;return {done:true,value:3,};},return(){returnArgs=arguments.length;return {done:false,value:null};},};let wrapper=Iterator.from(iter);wrapper.next(null);assert.sameValue(nextArgs,0);wrapper.return(1,2,3);assert.sameValue(returnArgs,0);" Program.both = true :=
  by kernel_rfl

theorem countsWrong : accepted "let nextArgs;let returnArgs;let iter={next(){nextArgs=arguments.length;return {done:true,value:3};},return(){returnArgs=arguments.length;return {done:false,value:null};},};let wrapper=Iterator.from(iter);wrapper.next(null);assert.sameValue(nextArgs,1);wrapper.return(1,2,3);assert.sameValue(returnArgs,0);" Program.both = false :=
  by kernel_rfl

theorem noPropertyReads : accepted "let gets=[];let result={get done(){gets.push('A');return true;},get value(){gets.push('B');return 4;},};let wrapper=Iterator.from({next(){return result;},});assert.sameValue(wrapper.next(),result);assert.compareArray(gets,[]);wrapper=Iterator.from({next(){return -2;},});assert.sameValue(wrapper.next(),-2);" Program.helpers = true :=
  by kernel_rfl

theorem wrongLog : accepted "let gets=[];let result={get done(){gets.push('A');return true;},get value(){gets.push('B');return 4;},};let wrapper=Iterator.from({next(){return result;},});assert.sameValue(wrapper.next(),result);assert.compareArray(gets,['A']);wrapper=Iterator.from({next(){return -2;},});assert.sameValue(wrapper.next(),-2);" Program.helpers = false :=
  by kernel_rfl

theorem arrayAndString : accepted "assert.compareArray(Array.from(Iterator.from([7,7])),[7,7]);assert.compareArray(Array.from(Iterator.from(new String('\\ud83d\\ude00b'))),['\\ud83d\\ude00','b']);" Program.helpers = true :=
  by kernel_rfl

theorem oneSurrogate : accepted "assert.compareArray(Array.from(Iterator.from('\\ud800a')),['\\ud800','a']);" Program.helpers = true :=
  by kernel_rfl

theorem defaultResult : accepted "const iter={};const wrapper=Iterator.from(iter);const result=wrapper.return();assert(result.hasOwnProperty('value'));assert.sameValue(result.value,undefined,'missing');assert.sameValue(result.done,true);" Program.both = true :=
  by kernel_rfl

theorem badDefault : accepted "const iter={};const wrapper=Iterator.from(iter);const result=wrapper.return();assert(result.hasOwnProperty('value'));assert.sameValue(result.value,undefined,'missing');assert.sameValue(result.done,false);" Program.both = false :=
  by kernel_rfl

theorem classLookup : accepted "let iter={next(){return {done:false,value:null,};},};const WrapForValidIteratorPrototype=Object.getPrototypeOf(Iterator.from(iter));assert.sameValue(Object.getPrototypeOf(WrapForValidIteratorPrototype),Iterator.prototype);class SubIterator extends Iterator {} assert.sameValue(Object.getPrototypeOf(SubIterator.from(iter)),WrapForValidIteratorPrototype);function* g(){yield 78;}const GeneratorPrototype=Object.getPrototypeOf(g());assert.sameValue(Object.getPrototypeOf(Iterator.from(g())),GeneratorPrototype);" Program.both = true :=
  by kernel_rfl
end JsProof.Test262.IteratorFrom

import Test262IteratorPlan
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.direct_iff
#print axioms JsProof.Objects.Iteration.capture_once
#print axioms JsProof.Objects.Iteration.step_agrees
#print axioms JsProof.Objects.Iteration.step_unfold
#print axioms JsProof.Objects.Iteration.step_non_callable
#print axioms JsProof.Objects.Iteration.step_non_object
#print axioms JsProof.Objects.Iteration.Moved.run
#print axioms JsProof.Objects.Iteration.step_iff
#print axioms JsProof.Objects.Iteration.Moved.unique
#print axioms JsProof.Objects.Iteration.Moved.live
#print axioms JsProof.Objects.Iteration.done_no_value
#print axioms JsProof.Objects.Iteration.skip_no_value
#print axioms JsProof.Objects.Iteration.skip_cannot_fail_value
#print axioms JsProof.Objects.Iteration.value_getter_error
#print axioms JsProof.Objects.Iteration.Pulled.run
#print axioms JsProof.Objects.Iteration.pull_iff
#print axioms JsProof.Objects.Iteration.Pulled.unique
#print axioms JsProof.Objects.Iteration.select_iff
#print axioms JsProof.Objects.Iteration.propagate
#print axioms JsProof.Objects.Iteration.zero_limit
#print axioms JsProof.Test262.IteratorPlan.operator_boundaries
#print axioms JsProof.Test262.IteratorPlan.Method.roundTrip
#print axioms JsProof.Test262.IteratorPlan.static_get
#print axioms JsProof.Test262.IteratorPlan.rejects_base
#print axioms JsProof.Test262.IteratorPlan.derived
#print axioms JsProof.Test262.IteratorPlan.raised_fresh
#print axioms JsProof.Test262.IteratorPlan.called_nullary
#print axioms JsProof.Test262.IteratorPlan.returned_once
#print axioms JsProof.Test262.IteratorPlan.item_deferred
#print axioms JsProof.Test262.IteratorPlan.empty_reduce
#print axioms JsProof.Test262.IteratorPlan.consume_iff
#print axioms JsProof.Test262.IteratorPlan.at_iff
#print axioms JsProof.Test262.IteratorPlan.operate_iff
#print axioms JsProof.Test262.IteratorPlan.resumed
#print axioms JsProof.Test262.IteratorPlan.setup_error_excluded
#print axioms JsProof.Test262.IteratorPlan.repeated_receiver
#print axioms JsProof.Test262.IteratorPlan.no_helper_reuse
#print axioms JsProof.Test262.IteratorPlan.constructor_observed
#print axioms JsProof.Test262.IteratorPlan.method_lookup
#print axioms JsProof.Test262.IteratorPlan.observe_iff
#print axioms JsProof.Test262.IteratorPlan.step_iff
#print axioms JsProof.Test262.IteratorPlan.steps_iff
#print axioms JsProof.Test262.IteratorPlan.run_iff
#print axioms JsProof.Test262.IteratorPlan.check_iff
#print axioms JsProof.Test262.IteratorPlan.Passed.unique
#print axioms JsProof.Test262.IteratorPlan.passBoth
#print axioms JsProof.Test262.IteratorPlan.lexAll
#print axioms JsProof.Test262.IteratorPlan.parse
#print axioms JsProof.Test262.IteratorPlan.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem zeroCloses : accepted "class CloseError extends Error{} class ThrowError extends Error{} class SampleIterator extends Iterator { next(){ return { done:false, get value(){ throw new ThrowError(); } }; } return(){throw new CloseError();} } let x=new SampleIterator().take(0);assert.throws(CloseError,function(){x.next();});" = true :=
  by kernel_rfl

theorem limitChanged : accepted "class CloseError extends Error{} class ThrowError extends Error{} class SampleIterator extends Iterator { next(){ return { done:false, get value(){ throw new ThrowError(); } }; } return(){throw new CloseError();} } let x=new SampleIterator().take(1);assert.throws(CloseError,function(){x.next();});" = false :=
  by kernel_rfl

theorem skipThenRead : accepted "class CloseError extends Error{} class ThrowError extends Error{} class SampleIterator extends Iterator { next(){ return { done:false, get value(){ throw new ThrowError(); } }; } return(){throw new CloseError();} } let x=new SampleIterator().drop(1);assert.throws(ThrowError,function(){x.next();});" = true :=
  by kernel_rfl

theorem wrongError : accepted "class CloseError extends Error{} class ThrowError extends Error{} class SampleIterator extends Iterator { next(){ return { done:false, get value(){ throw new ThrowError(); } }; } return(){throw new CloseError();} } let x=new SampleIterator().drop(1);assert.throws(Error,function(){x.next();});" = false :=
  by kernel_rfl

theorem skipValue : accepted "class CloseError extends Error{} class ThrowError extends Error{} class SampleIterator extends Iterator { next(){ return { done:true, get value(){ throw new ThrowError(); } }; } return(){throw new CloseError();} } let x=new SampleIterator().drop(1);assert.throws(ThrowError,function(){x.next();});" = false :=
  by kernel_rfl

theorem doneAborts : accepted "let returnCalls=0;class BaseIterator extends Iterator {return(){\n++returnCalls;return {};}} class AIterator extends BaseIterator {next(){return {get done(){throw new Error();},value:5};}} const it=new AIterator();assert.throws(Error,function(){it.reduce((a,b)=>a+b,0);});assert.sameValue(returnCalls,0,'clean');" = true :=
  by kernel_rfl

theorem notClosed : accepted "let returnCalls=0;class BaseIterator extends Iterator {return(){\n++returnCalls;return {};}} class AIterator extends BaseIterator {next(){return {get done(){throw new Error();},value:5};}} const it=new AIterator();assert.throws(Error,function(){it.reduce((a,b)=>a+b,0);});assert.sameValue(returnCalls,1,'clean');" = false :=
  by kernel_rfl

theorem getterAtCreation : accepted "class FirstIterator extends Iterator {get next(){throw new Test262Error();}} let q=new FirstIterator();assert.throws(Test262Error,function(){q.filter(()=>true);});" = true :=
  by kernel_rfl

theorem wrongStage : accepted "class FirstIterator extends Iterator {get next(){throw new Test262Error();}} let q=new FirstIterator().filter(()=>true);assert.throws(Test262Error,function(){q.next();});" = false :=
  by kernel_rfl

theorem finished : accepted "class EndIterator extends Iterator {next(){return {done:true,get value(){throw new Error();}};}}let e=new EndIterator();e.reduce(()=>{},3);" = true :=
  by kernel_rfl

theorem emptyWithoutSeed : accepted "class EndIterator extends Iterator {next(){return {done:true,get value(){throw new Error();}};}}let e=new EndIterator();e.reduce(()=>{});" = false :=
  by kernel_rfl

theorem actuallyClose : accepted "let returnCalls=0;class OneIterator extends Iterator {next(){return null;}return(){++returnCalls;return {};}}let a=new OneIterator().take(0);a.next();assert.sameValue(returnCalls,1);" = true :=
  by kernel_rfl

theorem noFakeCounter : accepted "let returnCalls=0;class OneIterator extends Iterator {next(){return null;}return(){+ +returnCalls;return {};}}let a=new OneIterator().take(0);a.next();assert.sameValue(returnCalls,1);" = false :=
  by kernel_rfl

theorem borrow : accepted "assert.throws(TypeError,function(){Iterator.prototype.toArray.call({next:7});});" = true :=
  by kernel_rfl

theorem stringNext : accepted "const h=Iterator.prototype.map.call({next:'x'},()=>0);assert.throws(TypeError,function(){h.next();});" = true :=
  by kernel_rfl

theorem newline : accepted "class EndIterator extends Iterator {next(){return\n{done:true,get value(){throw new Error();}};}}let e=new EndIterator();e.reduce(()=>{},3);" = false :=
  by kernel_rfl

theorem tail : accepted "class EndIterator extends Iterator {next(){return {done:true,get value(){throw new Error();}};}}let e=new EndIterator();e.reduce(()=>{},3);1;" = false :=
  by kernel_rfl

theorem secondObservation : accepted "class MoreIterator extends Iterator {next(){throw new Error();}}const k=new MoreIterator();assert.throws(Error,function(){k.reduce(()=>true);});assert.throws(Error,function(){k.reduce(()=>false,7);});" = true :=
  by kernel_rfl

theorem differentReceiver : accepted "class MoreIterator extends Iterator {next(){throw new Error();}}const k=new MoreIterator();assert.throws(Error,function(){k.reduce(()=>true);});assert.throws(Error,function(){z.reduce(()=>false,7);});" = false :=
  by kernel_rfl

theorem secondWrongThrow : accepted "class MoreIterator extends Iterator {next(){throw new Error();}}const k=new MoreIterator();assert.throws(Error,function(){k.reduce(()=>true);});assert.throws(TypeError,function(){k.reduce(()=>false,7);});" = false :=
  by kernel_rfl

theorem staleAfterReplacement : accepted "class MoreIterator extends Iterator {next(){throw new Error();}}let k=new MoreIterator();assert.throws(Error,function(){k.every(()=>false);});k=new MoreIterator().map(()=>true);assert.throws(Error,function(){k.next();});assert.throws(Error,function(){k.reduce(()=>{},1);});" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorPlan

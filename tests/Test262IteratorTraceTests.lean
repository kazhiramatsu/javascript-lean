import Test262IteratorTrace
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Eager.tick_iff
#print axioms JsProof.Objects.Iteration.Eager.Reaches.run
#print axioms JsProof.Objects.Iteration.Eager.drive_iff
#print axioms JsProof.Objects.Iteration.Eager.drive_monotone
#print axioms JsProof.Objects.Iteration.Eager.Reaches.unique
#print axioms JsProof.Objects.Iteration.Eager.Reaches.count
#print axioms JsProof.Objects.Iteration.Eager.callback_failure
#print axioms JsProof.Objects.Iteration.Eager.empty_unseeded
#print axioms JsProof.Objects.Iteration.Eager.first_unseeded
#print axioms JsProof.Objects.Iteration.Eager.first_seeded
#print axioms JsProof.Objects.Iteration.Eager.find_and_close
#print axioms JsProof.Test262.IteratorTrace.incremented
#print axioms JsProof.Test262.IteratorTrace.instanceOf_fresh
#print axioms JsProof.Test262.IteratorTrace.setFrame_phase
#print axioms JsProof.Test262.IteratorTrace.work_iff
#print axioms JsProof.Test262.IteratorTrace.dispatch_iff
#print axioms JsProof.Test262.IteratorTrace.commit_phase
#print axioms JsProof.Test262.IteratorTrace.restored
#print axioms JsProof.Test262.IteratorTrace.complete_after_return
#print axioms JsProof.Test262.IteratorTrace.completed_stays
#print axioms JsProof.Test262.IteratorTrace.suspended
#print axioms JsProof.Test262.IteratorTrace.nested_call
#print axioms JsProof.Test262.IteratorTrace.eager_iff
#print axioms JsProof.Test262.IteratorTrace.invoked
#print axioms JsProof.Test262.IteratorTrace.request_iff
#print axioms JsProof.Test262.IteratorTrace.Chained.run
#print axioms JsProof.Test262.IteratorTrace.false_of_guard
#print axioms JsProof.Test262.IteratorTrace.chain_iff
#print axioms JsProof.Test262.IteratorTrace.eval_iff
#print axioms JsProof.Test262.IteratorTrace.Evaluated.valid
#print axioms JsProof.Test262.IteratorTrace.assign_iff
#print axioms JsProof.Test262.IteratorTrace.constructor_observed
#print axioms JsProof.Test262.IteratorTrace.observe_iff
#print axioms JsProof.Test262.IteratorTrace.field_observed
#print axioms JsProof.Test262.IteratorTrace.same_iff
#print axioms JsProof.Test262.IteratorTrace.step_iff
#print axioms JsProof.Test262.IteratorTrace.steps_iff
#print axioms JsProof.Test262.IteratorTrace.run_iff
#print axioms JsProof.Test262.IteratorTrace.check_iff
#print axioms JsProof.Test262.IteratorTrace.Passed.unique
#print axioms JsProof.Test262.IteratorTrace.passBoth
#print axioms JsProof.Test262.IteratorTrace.lexAll
#print axioms JsProof.Test262.IteratorTrace.parse
#print axioms JsProof.Test262.IteratorTrace.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem earlySome : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++c;return {};}}let k=new FreshIterator();const valid=k.some(x=>x);assert.sameValue(valid,true);assert.sameValue(c,1);" = true :=
  by kernel_rfl

theorem reduceClosesAfterCallback : accepted "let c=0;class FreshIterator extends Iterator{next(){++c;return {done:false,value:9};}return(){++c;throw new Error();}}let k=new FreshIterator();assert.throws(Test262Error,function(){k.reduce(()=>{++c;throw new Test262Error();});});assert.sameValue(c,4);" = true :=
  by kernel_rfl

theorem reduceInitial : accepted "let c=0;class FreshIterator extends Iterator{next(){++c;return {done:false,value:9};}return(){++c;throw new Error();}}let k=new FreshIterator();assert.throws(Test262Error,function(){k.reduce(()=>{++c;throw new Test262Error();},0);});assert.sameValue(c,3);" = true :=
  by kernel_rfl

theorem emptyReduceNoClose : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:true,value:9};}return(){++c;return {};}}let k=new FreshIterator();assert.throws(TypeError,function(){k.reduce(()=>{});});assert.sameValue(c,0);" = true :=
  by kernel_rfl

theorem throwReplacesReturn : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}get return(){++c;throw new TypeError();}}let k=new FreshIterator();assert.throws(TypeError,function(){k.every(()=>false);});assert.sameValue(c,1);" = true :=
  by kernel_rfl

theorem throwPreservesThrow : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}get return(){++c;throw new TypeError();}}let k=new FreshIterator();assert.throws(Test262Error,function(){k.forEach(()=>{++c;throw new Test262Error();});});assert.sameValue(c,2);" = true :=
  by kernel_rfl

theorem forwardOnce : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++c;return {};}}let k=new FreshIterator();let h=k.map(x=>x).take(2).filter(()=>true).drop(0).map(x=>x);h.return();const d=h.next();h.return();assert.sameValue(c,1);assert.sameValue(d.done,true);" = true :=
  by kernel_rfl

theorem abruptCompletes : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++c;throw new Error();}}let k=new FreshIterator();k=k.flatMap(()=>{++c;throw new Test262Error();});assert.throws(Test262Error,function(){k.next();});const after=k.return();assert.sameValue(c,2);assert.sameValue(after.value,undefined);assert.sameValue(after.done,true);" = true :=
  by kernel_rfl

theorem noCloseAfterFailure : accepted "let c=0;class FreshIterator extends Iterator{next(){throw new Error();}return(){++c;return {};}}let k=new FreshIterator();k=k.map(x=>x);assert.throws(Error,function(){k.next();});k.return();assert.sameValue(c,0);" = true :=
  by kernel_rfl

theorem consumed : accepted "function* g(){yield -2;yield 4;}let c=0;class FreshIterator extends Iterator{get next(){let n=g();return function(){return n.next();};}return(){++c;throw new Error();}}let k=new FreshIterator();k=k.filter(()=>false);const d=k.next();assert.sameValue(d.done,true);assert.sameValue(c,0);" = true :=
  by kernel_rfl

theorem singletons : accepted "function* g(){yield -2;yield 4;}let c=0;class FreshIterator extends Iterator{get next(){let n=g();return function(){return n.next();};}return(){++c;return {};}}let k=new FreshIterator();k=k.flatMap(x=>[x]);const a=k.next();const b=k.next();k.return();assert.sameValue(a.value,-2);assert.sameValue(b.value,4);assert.sameValue(c,1);" = true :=
  by kernel_rfl

theorem wrongCloseCount : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:true,value:9};}return(){++c;return {};}}let k=new FreshIterator();k=k.map(x=>x);k.next();k.return();assert.sameValue(c,1);" = false :=
  by kernel_rfl

theorem wrongError : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++c;throw new Error();}}let k=new FreshIterator();assert.throws(Error,function(){k.forEach(()=>{++c;throw new Test262Error();});});" = false :=
  by kernel_rfl

theorem rejectYieldBreak : accepted "function* g(){yield/*\n*/ -2;yield 4;}let c=0;class FreshIterator extends Iterator{get next(){let n=g();return function(){return n.next();};}return(){++c;return {};}}let k=new FreshIterator();k=k.take(1);k.next();" = false :=
  by kernel_rfl

theorem rejectDeferred : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++c;return {};}}let k=new FreshIterator();k=k.filter(()=>false);assert.throws(TypeError,function(){k.next();});" = false :=
  by kernel_rfl

theorem rejectInvalidInsideClose : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:false,value:9};}return(){++unknown;throw new Error();}}let k=new FreshIterator();assert.throws(Test262Error,function(){k.map(()=>{++c;throw new Test262Error();}).next();});" = false :=
  by kernel_rfl

theorem constWrite : accepted "let c=0;class FreshIterator extends Iterator{next(){return {done:true,value:9};}return(){++c;return {};}}const k=new FreshIterator();k=k.drop(0);k.next();" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorTrace

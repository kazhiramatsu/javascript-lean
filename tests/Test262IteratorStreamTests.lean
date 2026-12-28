import Test262IteratorStream
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Series.appended
#print axioms JsProof.Objects.Iteration.Series.empty
#print axioms JsProof.Objects.Iteration.Series.stopped
#print axioms JsProof.Objects.Iteration.Series.outputs
#print axioms JsProof.Objects.Iteration.Series.remaining
#print axioms JsProof.Objects.Iteration.Collect.written
#print axioms JsProof.Objects.Iteration.Collect.Fills.run
#print axioms JsProof.Objects.Iteration.Collect.fill_iff
#print axioms JsProof.Objects.Iteration.Collect.Fills.unique
#print axioms JsProof.Test262.IteratorStream.hidden_comments
#print axioms JsProof.Test262.IteratorStream.loop_sound
#print axioms JsProof.Test262.IteratorStream.Yields.exact
#print axioms JsProof.Test262.IteratorStream.requested
#print axioms JsProof.Test262.IteratorStream.running_closed
#print axioms JsProof.Test262.IteratorStream.running_next
#print axioms JsProof.Test262.IteratorStream.created
#print axioms JsProof.Test262.IteratorStream.finite
#print axioms JsProof.Test262.IteratorStream.finite_return
#print axioms JsProof.Test262.IteratorStream.this_bound
#print axioms JsProof.Test262.IteratorStream.formal
#print axioms JsProof.Test262.IteratorStream.check_iff
#print axioms JsProof.Test262.IteratorStream.verified
#print axioms JsProof.Test262.IteratorStream.tests_this
#print axioms JsProof.Test262.IteratorStream.complete_ok
#print axioms JsProof.Test262.IteratorStream.identity
#print axioms JsProof.Test262.IteratorStream.next_generator
#print axioms JsProof.Test262.IteratorStream.close_generator
#print axioms JsProof.Test262.IteratorStream.helper
#print axioms JsProof.Test262.IteratorStream.callback_run
#print axioms JsProof.Test262.IteratorStream.access_iff
#print axioms JsProof.Test262.IteratorStream.eager_iff
#print axioms JsProof.Test262.IteratorStream.invoked
#print axioms JsProof.Test262.IteratorStream.Chained.run
#print axioms JsProof.Test262.IteratorStream.chain_iff
#print axioms JsProof.Test262.IteratorStream.eval_iff
#print axioms JsProof.Test262.IteratorStream.normal_iff
#print axioms JsProof.Test262.IteratorStream.acquired
#print axioms JsProof.Test262.IteratorStream.opened
#print axioms JsProof.Test262.IteratorStream.arrayFrom_iff
#print axioms JsProof.Test262.IteratorStream.drained_sound
#print axioms JsProof.Test262.IteratorStream.return_observed
#print axioms JsProof.Test262.IteratorStream.same_iff
#print axioms JsProof.Test262.IteratorStream.compare_iff
#print axioms JsProof.Test262.IteratorStream.observe_iff
#print axioms JsProof.Test262.IteratorStream.assign_iff
#print axioms JsProof.Test262.IteratorStream.unpacked
#print axioms JsProof.Test262.IteratorStream.scope_checked
#print axioms JsProof.Test262.IteratorStream.scope_restores
#print axioms JsProof.Test262.IteratorStream.step_iff
#print axioms JsProof.Test262.IteratorStream.steps_iff
#print axioms JsProof.Test262.IteratorStream.run_iff
#print axioms JsProof.Test262.IteratorStream.run_success
#print axioms JsProof.Test262.IteratorStream.accept_iff
#print axioms JsProof.Test262.IteratorStream.separate
#print axioms JsProof.Test262.IteratorStream.Steps.unique
#print axioms JsProof.Test262.IteratorStream.passBoth
#print axioms JsProof.Test262.IteratorStream.lexAll
#print axioms JsProof.Test262.IteratorStream.parse
#print axioms JsProof.Test262.IteratorStream.Program.both
#print axioms JsProof.Test262.IteratorStream.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem sharedAdvance : accepted "let a=(function*(){yield 3;yield 4;})();const b=a.map(t=>t);a.next();let {done,value}=b.next();assert.sameValue(done,false);assert.sameValue(value,4);" Program.both = true :=
  by kernel_rfl

theorem sharedClose : accepted "function* g(){yield 5;yield 6;yield 7;}let o=g();let h=o.take(2);o.return();let {done,value}=h.next();assert.sameValue(done,true);assert.sameValue(value,undefined);" Program.both = true :=
  by kernel_rfl

theorem stoppedByFind : accepted "function* g(){for(let i=2;i<6;++i){yield i;}}let o=g();let n=0;let x=o.find(k=>{++n;return k>2;});assert.sameValue(x,3);assert.sameValue(n,2);let {done,value}=o.next();assert.sameValue(done,true);assert.sameValue(value,undefined);" Program.both = true :=
  by kernel_rfl

theorem countDown : accepted "function* g(){for(let i=3;i>=1;--i){yield i;}}let n=0;assert.sameValue(g().every(a=>{++n;return a;}),true);assert.sameValue(n,3);" Program.both = true :=
  by kernel_rfl

theorem blockBindings : accepted "function* g(){yield 5;yield 6;yield 7;}const h=g().drop(1);{let {done,value}=h.next();assert.sameValue(done,false);assert.sameValue(value,6);}{let {done,value}=h.next();assert.sameValue(done,false);assert.sameValue(value,7);}" Program.both = true :=
  by kernel_rfl

theorem nextAfterClosed : accepted "function* g(){yield 5;yield 6;yield 7;}let x=g();let {value,done}=x.next();x.return();({done,value}=x.next());assert.sameValue(done,true);assert.sameValue(value,undefined);" Program.both = true :=
  by kernel_rfl

theorem arrayNoClose : accepted "let a=[4,7,0][Symbol.iterator]();assert.sameValue(a.return,undefined);assert.sameValue(a.some(n=>n>5),true);let {done,value}=a.next();assert.sameValue(done,false);assert.sameValue(value,0);" Program.both = true :=
  by kernel_rfl

theorem callbacks : accepted "function* g(){yield 5;yield 6;yield 7;}let expectedThis=function(){return this;}.call(undefined);const h=g().flatMap(function(q){assert.sameValue(this,expectedThis);return [q];});let {done,value}=h.next();assert.sameValue(done,false);assert.sameValue(value,5);" Program.both = true :=
  by kernel_rfl

theorem emptyReduce : accepted "let h=(function*(){})();const acc={};assert.throws(TypeError,function(){h.reduce(()=>{});});assert.sameValue(h.reduce(()=>{},acc),acc);" Program.both = true :=
  by kernel_rfl

theorem indices : accepted "function* g(){yield 'm';yield 'z';}let n=0;let h=g().flatMap((v,k)=>{switch(v){case 'm':assert.sameValue(k,0);++n;return [6,5];case 'z':assert.sameValue(k,1);++n;return [7];default:throw new Error();}});for(let j of h);assert.sameValue(n,2);" Program.both = true :=
  by kernel_rfl

theorem memo : accepted "function* g(){yield 'r';yield 's';}let obj={};let n=0;const end=g().reduce((a,v,k)=>{switch(v){case 'r':assert.sameValue(a,obj);assert.sameValue(k,0);break;case 's':assert.sameValue(a,'r');assert.sameValue(k,1);break;default:throw new Error();}++n;return v;},obj);assert.sameValue(end,'s');assert.sameValue(n,2);" Program.both = true :=
  by kernel_rfl

theorem cap : accepted "function* g(){let i=8;while(true){yield i;++i;}}assert.compareArray(Array.from(g().take(2)),[8,9]);" Program.helpers = true :=
  by kernel_rfl

theorem copy : accepted "function* g(){yield 5;yield 6;yield 7;}assert.compareArray(Array.from(g().map(v=>v*2)),[10,12,14]);assert.compareArray(Array.from(g().take(Infinity)),[5,6,7]);" Program.helpers = true :=
  by kernel_rfl

theorem objects : accepted "let a=(function*(){yield 3;yield 4;})();const o={};assert.compareArray(Array.from(a.map(()=>o)),[o,o]);" Program.helpers = true :=
  by kernel_rfl

theorem wrongPosition : accepted "let a=(function*(){yield 3;yield 4;})();let b=a.filter(()=>true);a.next();let {done,value}=b.next();assert.sameValue(done,false);assert.sameValue(value,3);" Program.both = false :=
  by kernel_rfl

theorem wrongMode : accepted "function* g(){yield 5;yield 6;yield 7;}let expectedThis=undefined;let h=g().map(function(v){assert.sameValue(this,expectedThis);return v;});let {done,value}=h.next();assert.sameValue(done,false);assert.sameValue(value,5);" Program.both = false :=
  by kernel_rfl

theorem wrongThisArrow : accepted "function* g(){yield 5;yield 6;yield 7;}let expectedThis=function(){return this;}.call(undefined);let h=g().map(v=>{assert.sameValue(this,expectedThis);return v;});let {done,value}=h.next();assert.sameValue(done,false);assert.sameValue(value,5);" Program.both = false :=
  by kernel_rfl

theorem wrongCount : accepted "function* g(){for(let i=2;i<6;++i){yield i;}}let x=g().filter(()=>true);let n=0;for(let i of x);assert.sameValue(n,4);" Program.both = false :=
  by kernel_rfl

theorem badYield : accepted "function* g(){yield/*\n*/5;yield 6;yield 7;}assert.sameValue(g().some(()=>true),true);" Program.both = false :=
  by kernel_rfl

theorem noFuel : accepted "function* g(){let i=8;while(true){yield i;++i;}}let i=g();assert.throws(TypeError,function(){i.reduce(()=>{});});" Program.both = false :=
  by kernel_rfl

theorem unboundedFrom : accepted "function* g(){let i=8;while(true){yield i;++i;}}assert.compareArray(Array.from(g()),[]);" Program.helpers = false :=
  by kernel_rfl

theorem localScopes : accepted "function* g(){yield 7;}{let y=g().drop(Number.MAX_SAFE_INTEGER);let {done,value}=y.next();assert.sameValue(done,true);}{let y=g().drop(0);let {value,done}=y.next();assert.sameValue(value,7);}" Program.both = true :=
  by kernel_rfl

theorem localMismatch : accepted "function* g(){yield 7;}{let y=g().drop(0);let {done,value}=x.next();assert.sameValue(done,false);}" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorStream

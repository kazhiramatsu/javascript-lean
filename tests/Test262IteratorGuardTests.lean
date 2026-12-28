import Test262IteratorGuard
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Guard.compatible
#print axioms JsProof.Objects.Iteration.Guard.special
#print axioms JsProof.Objects.Iteration.Guard.exceeds
#print axioms JsProof.Objects.Iteration.Guard.changes
#print axioms JsProof.Objects.Iteration.Guard.safe_natural
#print axioms JsProof.Objects.Iteration.Guard.boundary
#print axioms JsProof.Objects.Iteration.Guard.trunc_negative_fraction
#print axioms JsProof.Objects.Iteration.Guard.validate_iff
#print axioms JsProof.Objects.Iteration.Guard.callback_property_irrelevant
#print axioms JsProof.Objects.Iteration.Guard.conversion_throw
#print axioms JsProof.Objects.Iteration.Guard.count_accepted
#print axioms JsProof.Objects.Iteration.Guard.count_rejected
#print axioms JsProof.Objects.Iteration.Guard.after_iff
#print axioms JsProof.Objects.Iteration.Guard.enter_iff
#print axioms JsProof.Objects.Iteration.Guard.object_required
#print axioms JsProof.Objects.Iteration.Guard.callback_rejected
#print axioms JsProof.Objects.Iteration.Guard.conversion_failed
#print axioms JsProof.Objects.Iteration.Guard.large_limit_closes
#print axioms JsProof.Objects.Iteration.Guard.captured_only_after_success
#print axioms JsProof.Test262.IteratorGuard.poisoned
#print axioms JsProof.Test262.IteratorGuard.exact_addition
#print axioms JsProof.Test262.IteratorGuard.callback_does_not_run
#print axioms JsProof.Test262.IteratorGuard.one_entry
#print axioms JsProof.Test262.IteratorGuard.flag_set
#print axioms JsProof.Test262.IteratorGuard.generator_result
#print axioms JsProof.Test262.IteratorGuard.nonobject_first
#print axioms JsProof.Test262.IteratorGuard.method_get
#print axioms JsProof.Test262.IteratorGuard.finish_first_iff
#print axioms JsProof.Test262.IteratorGuard.continue_iff
#print axioms JsProof.Test262.IteratorGuard.execute_iff
#print axioms JsProof.Test262.IteratorGuard.match_iff
#print axioms JsProof.Test262.IteratorGuard.mismatch
#print axioms JsProof.Test262.IteratorGuard.returned_normally
#print axioms JsProof.Test262.IteratorGuard.observed_getter
#print axioms JsProof.Test262.IteratorGuard.simple_iff
#print axioms JsProof.Test262.IteratorGuard.command_iff
#print axioms JsProof.Test262.IteratorGuard.Trace.run_iff
#print axioms JsProof.Test262.IteratorGuard.Trace.unique
#print axioms JsProof.Test262.IteratorGuard.failed_step
#print axioms JsProof.Test262.IteratorGuard.Trace.witness
#print axioms JsProof.Test262.IteratorGuard.Witness.actual
#print axioms JsProof.Test262.IteratorGuard.Trace.exclusive
#print axioms JsProof.Test262.IteratorGuard.outcome_iff
#print axioms JsProof.Test262.IteratorGuard.check_iff
#print axioms JsProof.Test262.IteratorGuard.separates_iff
#print axioms JsProof.Test262.IteratorGuard.passBoth
#print axioms JsProof.Test262.IteratorGuard.draftBoth
#print axioms JsProof.Test262.IteratorGuard.lexAll
#print axioms JsProof.Test262.IteratorGuard.parse
#print axioms JsProof.Test262.IteratorGuard.Program.both
#print axioms JsProof.Test262.IteratorGuard.Program.helpers
#print axioms JsProof.Test262.IteratorGuard.Program.draftGetter
#print axioms JsProof.Test262.IteratorGuard.Program.draftLimit
#print axioms JsProof.Test262.IteratorGuard.Program.draftEffects

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem effectOrder : accepted "let effects=[];Iterator.prototype.drop.call({get next(){effects.push('b');return function(){return {done:true,value:undefined};};}},{valueOf(){effects.push('a');return 3;}});assert.compareArray(effects,['a','b']);" Program.helpers = true :=
  by kernel_rfl

theorem wrongOrder : accepted "let effects=[];Iterator.prototype.drop.call({get next(){effects.push('b');return function(){return {done:true,value:undefined};};}},{valueOf(){effects.push('a');return 3;}});assert.compareArray(effects,['b','a']);" Program.helpers = false :=
  by kernel_rfl

theorem helperMismatch : accepted "let effects=[];Iterator.prototype.drop.call({get next(){effects.push('b');return function(){return {done:true,value:undefined};};}},{valueOf(){effects.push('a');return 3;}});assert.compareArray(effects,['a','b']);" Program.both = false :=
  by kernel_rfl

theorem closedOnArgument : accepted "let closed=false;let closable={__proto__:Iterator.prototype,get next(){throw new Test262Error('poison');},return(){closed=true;return {};}};assert.throws(TypeError,function(){closable.map(null);});assert.sameValue(closed,true);" Program.both = true :=
  by kernel_rfl

theorem wrongClose : accepted "let closed=false;let closable={__proto__:Iterator.prototype,get next(){throw new Test262Error('poison');},return(){closed=true;return {};}};assert.throws(TypeError,function(){closable.map(null);});assert.sameValue(closed,false);" Program.both = false :=
  by kernel_rfl

theorem getterFailure : accepted "let closed=false;let closable={__proto__:Iterator.prototype,get next(){throw new Test262Error('poison');},return(){closed=true;return {};}};class ShouldNotGetValueOf{}assert.throws(ShouldNotGetValueOf,function(){closable.drop({get valueOf(){throw new ShouldNotGetValueOf();}});});assert.sameValue(closed,true);" Program.both = true :=
  by kernel_rfl

theorem noCoercion : accepted "let effects=[];Iterator.prototype.reduce.call({get next(){effects.push('n');return function(){return {done:true,value:undefined};};}},()=>{}, {valueOf(){effects.push('seed');}});assert.compareArray(effects,['n']);" Program.helpers = true :=
  by kernel_rfl

theorem poisonInstalled : accepted "Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){Iterator.prototype.find.call(4,()=>{});});" Program.both = true :=
  by kernel_rfl

theorem poisonNotRead : accepted "Object.defineProperty(Number.prototype,'next',{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Iterator.prototype.find.call(4,()=>{});});" Program.both = false :=
  by kernel_rfl

theorem seedless : accepted "function* gen(){yield 4;} let nonCallable={};assert.throws(TypeError,function(){gen().reduce(nonCallable);});gen().reduce(()=>{});" Program.both = true :=
  by kernel_rfl

theorem yieldBreak : accepted "function* gen(){yield\n4;} let nonCallable={};assert.throws(TypeError,function(){gen().reduce(nonCallable);});gen().reduce(()=>{});" Program.both = false :=
  by kernel_rfl

theorem truncates : accepted "function* g(){} g().drop(-0.5);g().drop(Infinity);g().drop(Number.MAX_SAFE_INTEGER); assert.throws(RangeError,()=>{g().drop();});" Program.both = true :=
  by kernel_rfl

theorem counter : accepted "function* g(){} g().drop(-1.5);g().drop(Infinity);g().drop(Number.MAX_SAFE_INTEGER); assert.throws(RangeError,()=>{g().drop();});" Program.both = false :=
  by kernel_rfl

theorem largeAccepted : accepted "function* g(){} assert.throws(RangeError,()=>{g().take(Number.MAX_SAFE_INTEGER+1);});" Program.both = false :=
  by kernel_rfl

theorem largeSplit : accepted "function* g(){} assert.throws(RangeError,()=>{g().take(Number.MAX_SAFE_INTEGER+1);});" Program.draftLimit = true :=
  by kernel_rfl

theorem wrongReason : accepted "function* g(){} assert.throws(RangeError,()=>{g().take(Number.MAX_SAFE_INTEGER+1);});" Program.draftGetter = false :=
  by kernel_rfl

theorem largeGetter : accepted "let closed=false;let closable={__proto__:Iterator.prototype,get next(){throw new Test262Error('poison');},return(){closed=true;return {};}};assert.throws(RangeError,function(){closable.drop(Number.MAX_SAFE_INTEGER+1);});assert.sameValue(closed,true);" Program.draftGetter = true :=
  by kernel_rfl

theorem wrongGetter : accepted "let closed=false;let closable={__proto__:Iterator.prototype,get next(){throw new Test262Error('poison');},return(){closed=true;return {};}};assert.throws(RangeError,function(){closable.drop(Number.MAX_SAFE_INTEGER+1);});assert.sameValue(closed,true);" Program.draftLimit = false :=
  by kernel_rfl

theorem largeEffect : accepted "let effects=[];assert.throws(RangeError,()=>{Iterator.prototype.take.call({get next(){effects.push('b');return function(){return {done:true,value:undefined};};}},{valueOf(){effects.push('a');return Number.MAX_SAFE_INTEGER+1;}});});assert.compareArray(effects,['a']);" Program.draftEffects = true :=
  by kernel_rfl

theorem largeNotOrdinary : accepted "let effects=[];assert.throws(RangeError,()=>{Iterator.prototype.take.call({get next(){effects.push('b');return function(){return {done:true,value:undefined};};}},{valueOf(){effects.push('a');return Number.MAX_SAFE_INTEGER+1;}});});assert.compareArray(effects,['a']);" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.IteratorGuard

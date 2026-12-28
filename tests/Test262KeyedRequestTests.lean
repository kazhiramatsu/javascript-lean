import Test262KeyedRequest
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedRequest.lexAll
#print axioms JsProof.Test262.KeyedRequest.parse
#print axioms JsProof.Test262.KeyedRequest.Program.both
#print axioms JsProof.Test262.KeyedRequest.Program.strictOnly
#print axioms JsProof.Test262.KeyedRequest.saves
#print axioms JsProof.Test262.KeyedRequest.fresh_error
#print axioms JsProof.Test262.KeyedRequest.handler_here
#print axioms JsProof.Test262.KeyedRequest.updated
#print axioms JsProof.Test262.KeyedRequest.mutation
#print axioms JsProof.Test262.KeyedRequest.mutates_before_throw
#print axioms JsProof.Test262.KeyedRequest.counter
#print axioms JsProof.Test262.KeyedRequest.checks
#print axioms JsProof.Test262.KeyedRequest.history_finish
#print axioms JsProof.Test262.KeyedRequest.history_body
#print axioms JsProof.Test262.KeyedRequest.called_once
#print axioms JsProof.Test262.KeyedRequest.events
#print axioms JsProof.Test262.KeyedRequest.stage_iff
#print axioms JsProof.Test262.KeyedRequest.eval_iff
#print axioms JsProof.Test262.KeyedRequest.normal_iff
#print axioms JsProof.Test262.KeyedRequest.caught_sound
#print axioms JsProof.Test262.KeyedRequest.caught_complete
#print axioms JsProof.Test262.KeyedRequest.step_iff
#print axioms JsProof.Test262.KeyedRequest.steps_iff
#print axioms JsProof.Test262.KeyedRequest.check_iff
#print axioms JsProof.Test262.KeyedRequest.Passed.unique
#print axioms JsProof.Test262.KeyedRequest.strict_receiver
#print axioms JsProof.Test262.KeyedRequest.passBoth
#print axioms JsProof.Test262.KeyedRequest.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem key_equivalence : accepted "var m = new Map(); m.getOrInsert(-0, 7); assert.sameValue(m.getOrInsert(+0, 1), 7);" Program.both = true :=
  by kernel_rfl

theorem nan_hit : accepted "var m = new Map([[NaN, 5]]); assert.sameValue(m.getOrInsertComputed(NaN, function(){throw new Error();}), 5);" Program.both = true :=
  by kernel_rfl

theorem direct_missing : accepted "let m = new Map(); m.getOrInsert(9); assert.sameValue(m.has(9),true);assert.sameValue(m.get(9),undefined);" Program.both = true :=
  by kernel_rfl

theorem abrupt_overwrite : accepted "var m=new Map();assert.throws(Error,function(){m.getOrInsertComputed(2,()=>{m.set(2,'new');throw new Error()})});assert.sameValue(m.get(2),'new',);" Program.both = true :=
  by kernel_rfl

theorem abrupt_other : accepted "var m=new WeakMap();var k={};var r={};assert.throws(Error,function(){m.getOrInsertComputed(k,function(){m.set(r,6);throw new Error('a')})});assert.sameValue(m.has(k),false)\nassert.sameValue(m.get(r),6)" Program.both = true :=
  by kernel_rfl

theorem no_rollback : accepted "let m=new Map();assert.throws(Error,function(){m.getOrInsertComputed(4,()=>{m.set(7,5);throw new Error()})});assert.sameValue(m.has(7),false);" Program.both = false :=
  by kernel_rfl

theorem hit_must_validate : accepted "var m=new Map([[6,7]]);assert.throws(TypeError,function(){m.getOrInsertComputed(6,[])});" Program.both = true :=
  by kernel_rfl

theorem weak_unregistered : accepted "var m=new WeakMap();var k=Symbol();assert.sameValue(m.getOrInsertComputed(k,()=>4),4);assert.sameValue(m.get(k),4);" Program.both = true :=
  by kernel_rfl

theorem weak_registered : accepted "var m=new WeakMap();assert.throws(TypeError,function(){m.getOrInsert(Symbol.for('k'),7)},'symbol');" Program.both = true :=
  by kernel_rfl

theorem one_call : accepted "var m=new Map([[8,2]]);var n=2;function cb(){n+=3;throw new Error('x');}assert.sameValue(m.getOrInsertComputed(8,cb),2);assert.throws(Error,function(){m.getOrInsertComputed(6,cb)},Error);assert.sameValue(n,5);" Program.both = true :=
  by kernel_rfl

theorem no_duplicate : accepted "var m=new Map(); m.getOrInsertComputed(6,()=>{m.set(6,3);return 4;});assert.sameValue(m.get(6),4);assert.sameValue(m.size,1);" Program.both = true :=
  by kernel_rfl

theorem fallthrough : accepted "var m=new Map();m.getOrInsertComputed(9,()=>{m.set(9,1)});assert.sameValue(m.get(9),undefined);" Program.both = true :=
  by kernel_rfl

theorem strict_rest : accepted "var m=new Map(); m.getOrInsertComputed(-0,function(...xs){assert.sameValue(this,undefined);assert.sameValue(xs.length,1);assert.sameValue(xs[0],0);});" Program.strictOnly = true :=
  by kernel_rfl

theorem strict_arguments : accepted "let m=new WeakMap();let id=Symbol('z');m.getOrInsertComputed(id,function(){assert.sameValue(this,undefined);assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],id);});" Program.strictOnly = true :=
  by kernel_rfl

theorem wrong_receiver : accepted "var m=new Map();m.getOrInsertComputed(8,function(){assert.sameValue(this,0);assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],8);});" Program.strictOnly = false :=
  by kernel_rfl

theorem typo : accepted "var m=new Map();assert.sameValue(m.getOrInsertComputed(2,()=>3),4);" Program.both = false :=
  by kernel_rfl

theorem wrong_throws : accepted "var m=new Map();assert.throws(TypeError,function(){m.getOrInsertComputed(1,()=>{throw new Error()})});" Program.both = false :=
  by kernel_rfl

theorem colliding_names : accepted "let m=new Map();var m=new Map();assert.sameValue(m.getOrInsert(1,2),2);" Program.both = false :=
  by kernel_rfl

theorem shadows : accepted "let assert=0;var m=new Map();assert.sameValue(m.getOrInsert(1,2),2);" Program.both = false :=
  by kernel_rfl

theorem arrow_asi : accepted "var m=new Map();assert.sameValue(m.getOrInsertComputed(1,()\n=>2),2);" Program.both = false :=
  by kernel_rfl

theorem return_asi : accepted "var m=new Map();assert.sameValue(m.getOrInsertComputed(1,()=>{return /*\n*/ 9;}),9);" Program.both = false :=
  by kernel_rfl

theorem unconsumed : accepted "let m=new Map(); assert.sameValue(m.getOrInsert(0,0),0); other();" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedRequest

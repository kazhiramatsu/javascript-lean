import Test262KeyedEach
import ObjectKeyedRevisit
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.walk_sound
#print axioms JsProof.Objects.Keyed.ForEach.complete
#print axioms JsProof.Objects.Keyed.walk_iff
#print axioms JsProof.Objects.Keyed.forEach_iff
#print axioms JsProof.Objects.Keyed.ForEach.deterministic
#print axioms JsProof.Objects.Keyed.ForEach.unchanged
#print axioms JsProof.Objects.Keyed.ForEach.last_error
#print axioms JsProof.Objects.Keyed.no_finish
#print axioms JsProof.Objects.Keyed.rotate_next
#print axioms JsProof.Objects.Keyed.rotating_live
#print axioms JsProof.Objects.Keyed.rotating_set
#print axioms JsProof.Objects.Keyed.rotating_never
#print axioms JsProof.Objects.Keyed.rotating_none
#print axioms JsProof.Test262.KeyedEach.lexAll
#print axioms JsProof.Test262.KeyedEach.parse
#print axioms JsProof.Test262.KeyedEach.Program.both
#print axioms JsProof.Test262.KeyedEach.Program.strictOnly
#print axioms JsProof.Test262.KeyedEach.Program.sloppy
#print axioms JsProof.Test262.KeyedEach.frame_order
#print axioms JsProof.Test262.KeyedEach.enter_iff
#print axioms JsProof.Test262.KeyedEach.editArray_iff
#print axioms JsProof.Test262.KeyedEach.fromArray_iff
#print axioms JsProof.Test262.KeyedEach.pair_data
#print axioms JsProof.Test262.KeyedEach.append_iff
#print axioms JsProof.Test262.KeyedEach.expected_iff
#print axioms JsProof.Test262.KeyedEach.updates_iff
#print axioms JsProof.Test262.KeyedEach.branch_iff
#print axioms JsProof.Test262.KeyedEach.inner_iff
#print axioms JsProof.Test262.KeyedEach.body_iff
#print axioms JsProof.Test262.KeyedEach.action_iff
#print axioms JsProof.Test262.KeyedEach.locate_iff
#print axioms JsProof.Test262.KeyedEach.dispatch_iff
#print axioms JsProof.Test262.KeyedEach.invoke_iff
#print axioms JsProof.Test262.KeyedEach.Dispatched.abrupt
#print axioms JsProof.Test262.KeyedEach.noncallable
#print axioms JsProof.Test262.KeyedEach.Invoked.noncallable
#print axioms JsProof.Test262.KeyedEach.field_iff
#print axioms JsProof.Test262.KeyedEach.get_iff
#print axioms JsProof.Test262.KeyedEach.actual_iff
#print axioms JsProof.Test262.KeyedEach.observe_iff
#print axioms JsProof.Test262.KeyedEach.check_iff
#print axioms JsProof.Test262.KeyedEach.step_iff
#print axioms JsProof.Test262.KeyedEach.steps_iff
#print axioms JsProof.Test262.KeyedEach.run_iff
#print axioms JsProof.Test262.KeyedEach.Passed.unique
#print axioms JsProof.Test262.KeyedEach.accepted_iff
#print axioms JsProof.Test262.KeyedEach.passMode
#print axioms JsProof.Test262.KeyedEach.passSloppy
#print axioms JsProof.Test262.KeyedEach.passStrict
#print axioms JsProof.Test262.KeyedEach.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem invalid_on_empty : accepted "var m=new Map();assert.throws(TypeError,function(){m.forEach(false);});" Program.both = true :=
  by kernel_rfl

theorem invalid_symbol : accepted "var s=new Set([2]);assert.throws(TypeError,function(){s.forEach(Symbol());});" Program.both = true :=
  by kernel_rfl

theorem normal_return : accepted "var map=new Map([[1,2]]);var result=map.forEach(function(){return true;});assert.sameValue(result,undefined);" Program.both = true :=
  by kernel_rfl

theorem explicit_this : accepted "var s=new Set([4]);var thisArg={};var counter=0;s.forEach(function(){assert.sameValue(this,thisArg);counter++;},thisArg);assert.sameValue(counter,1);" Program.both = true :=
  by kernel_rfl

theorem strict_observed : accepted "var m=new Map([[1,2]]);var _this=[];m.forEach(function(){_this.push(this);});assert.sameValue(_this[0],undefined);" Program.strictOnly = true :=
  by kernel_rfl

theorem sloppy_observed : accepted "var m=new Map([[1,2]]);var _this=[];m.forEach(function(){_this.push(this);});assert.sameValue(_this[0],this);" Program.sloppy = true :=
  by kernel_rfl

theorem strict_mismatch : accepted "var m=new Map([[1,2]]);var _this=[];m.forEach(function(){_this.push(this);});assert.sameValue(_this[0],this);" Program.strictOnly = false :=
  by kernel_rfl

theorem arrow : accepted "var s=new Set([4]);var usurper={};var counter=0;s.forEach(_=>{assert.notSameValue(this,usurper);counter++;},usurper);assert.sameValue(counter,1);" Program.both = true :=
  by kernel_rfl

theorem shift_source : accepted "var expects=[7,8];var s=new Set(expects);s.forEach(function(value){assert.sameValue(value,expects.shift());});assert.sameValue(expects.length,0);" Program.both = true :=
  by kernel_rfl

theorem retake : accepted "var s=new Set([4,5]);var expects=[4,5,4];s.forEach(function(value,entry,set){var expect=expects.shift();if(value===5){set.delete(4);set.add(4);}assert.sameValue(value,expect);assert.sameValue(entry,expect);assert.sameValue(set,s);});assert.sameValue(expects.length,0);" Program.both = true :=
  by kernel_rfl

theorem named : accepted "var map=new Map([[1,2]]);var results=[];var callback=function(value,key,thisArg){results.push({value:value,key:key,thisArg:thisArg});};map.forEach(callback);assert.sameValue(results[0].thisArg,map);assert.sameValue(results[0].value,2);" Program.both = true :=
  by kernel_rfl

theorem rebind : accepted "var m=new Map([[3,1]]);var callback=function(value){results.push(value);};var results=[];m.forEach(callback);results=[];m.forEach(callback);assert.sameValue(results.length,1);" Program.both = true :=
  by kernel_rfl

theorem map_mutate : accepted "var map=new Map([[1,2],[3,4]]);var count=0;var results=[];map.forEach(function(value,key){if(count===0){map.delete(3);map.set(5,6);}results.push({value:value,key:key});count++;});var result=results.pop();assert.sameValue(count,2);assert.sameValue(result.key,5);" Program.both = true :=
  by kernel_rfl

theorem throw_retains : accepted "var s=new Set([3,4]);var counter=0;assert.throws(Error,function(){s.forEach(function(){counter++;throw new Error();});});assert.sameValue(counter,1);" Program.both = true :=
  by kernel_rfl

theorem wrong_exception : accepted "var s=new Set([4]);assert.throws(TypeError,function(){s.forEach(function(){throw new Error();});});" Program.both = false :=
  by kernel_rfl

theorem no_entry_no_throw : accepted "var s=new Set();assert.throws(Error,function(){s.forEach(function(){throw new Error();});});" Program.both = false :=
  by kernel_rfl

theorem wrong_control : accepted "var s=new Set([1]);var expects=[2];s.forEach(function(value){assert.sameValue(value,expects.shift());});assert.sameValue(expects.length,0);" Program.both = false :=
  by kernel_rfl

theorem wrong_postfix : accepted "var s=new Set([2]);var counter=0;s.forEach(function(){counter/*\n*/++;});assert.sameValue(counter,1);" Program.both = false :=
  by kernel_rfl

theorem wrong_param : accepted "var s=new Set([2]);var expects=[2];s.forEach(function(value){assert.sameValue(entry,expects.shift());});assert.sameValue(expects.length,0);" Program.both = false :=
  by kernel_rfl

theorem symbol_pop : accepted "var s=Symbol(6);var map=new Map([[s,0]]);var results=[];map.forEach(function(value,key){results.push({value:value,key:key});});var result=results.pop();assert.sameValue(result.key,s);" Program.both = true :=
  by kernel_rfl

theorem true_returns : accepted "var s=new Set();assert.sameValue(s.forEach(function(){}),undefined);" Program.both = true :=
  by kernel_rfl

theorem arrow_newline : accepted "var s=new Set([1]);var counter=0;s.forEach(_\n=>{counter++;});assert.sameValue(counter,1);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedEach

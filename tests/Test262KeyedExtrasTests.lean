import Test262KeyedExtras
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.KeyedExtras.lexAll
#print axioms JsProof.Test262.KeyedExtras.parse
#print axioms JsProof.Test262.KeyedExtras.Program.both
#print axioms JsProof.Test262.KeyedExtras.Program.helpers
#print axioms JsProof.Test262.KeyedExtras.Program.dynamic
#print axioms JsProof.Test262.KeyedExtras.pushes
#print axioms JsProof.Test262.KeyedExtras.collected
#print axioms JsProof.Test262.KeyedExtras.agree_iff
#print axioms JsProof.Test262.KeyedExtras.order_iff
#print axioms JsProof.Test262.KeyedExtras.loop_iff
#print axioms JsProof.Test262.KeyedExtras.capture_iff
#print axioms JsProof.Test262.KeyedExtras.captured_zero
#print axioms JsProof.Test262.KeyedExtras.denied
#print axioms JsProof.Test262.KeyedExtras.make_iff
#print axioms JsProof.Test262.KeyedExtras.bound_two_objects
#print axioms JsProof.Test262.KeyedExtras.created_with
#print axioms JsProof.Test262.KeyedExtras.invoke_sound
#print axioms JsProof.Test262.KeyedExtras.action_sound
#print axioms JsProof.Test262.KeyedExtras.forms_sound
#print axioms JsProof.Test262.KeyedExtras.ready
#print axioms JsProof.Test262.KeyedExtras.early
#print axioms JsProof.Test262.KeyedExtras.attempted
#print axioms JsProof.Test262.KeyedExtras.rejected_all
#print axioms JsProof.Test262.KeyedExtras.unchanged
#print axioms JsProof.Test262.KeyedExtras.invalid_sound
#print axioms JsProof.Test262.KeyedExtras.satisfied
#print axioms JsProof.Test262.KeyedExtras.accept_sound
#print axioms JsProof.Test262.KeyedExtras.modes_disjoint
#print axioms JsProof.Test262.KeyedExtras.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem pop_observations : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:v,key:k});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = true :=
  by kernel_rfl

theorem direct_pop : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsert(-0,3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:v,key:k});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = true :=
  by kernel_rfl

theorem pop_not_fifo : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:v,key:k});});var e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = false :=
  by kernel_rfl

theorem wrong_key : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:v,key:k});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,-0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = false :=
  by kernel_rfl

theorem wrong_callback : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:k,key:v});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = false :=
  by kernel_rfl

theorem shadowed_stack : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,a){a.push({value:v,key:a});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = false :=
  by kernel_rfl

theorem overpop : accepted "var tag=Symbol(5);const r=new Map([[tag,7]]);r.getOrInsertComputed(-0,()=>3);assert.sameValue(r.size,2);var a=[];r.forEach(function(v,k){a.push({value:v,key:k});});var e=a.pop();assert.sameValue(e.value,3);assert.sameValue(e.key,+0);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);e=a.pop();assert.sameValue(e.value,7);assert.sameValue(e.key,tag);" Program.both = false :=
  by kernel_rfl

theorem capture_zeros : accepted "for(var x of [-0,+0]){var m=new Map();var k;m.getOrInsertComputed(x,function(y){k=y;});assert.sameValue(+0,k);}" Program.both = true :=
  by kernel_rfl

theorem capture_nonzero : accepted "for(var x of [-0,3,+0]){var m=new Map();var k;m.getOrInsertComputed(x,function(y){k=y;});assert.sameValue(+0,k);}" Program.both = false :=
  by kernel_rfl

theorem capture_wrong_key : accepted "for(var x of [-0,3,+0]){var m=new Map();var k;m.getOrInsertComputed(x,function(y){k=x;});assert.sameValue(+0,k);}" Program.both = false :=
  by kernel_rfl

theorem capture_shadow : accepted "for(var x of [-0,3,+0]){var m=new Map();var k;m.getOrInsertComputed(x,function(k){k=k;});assert.sameValue(+0,k);}" Program.both = false :=
  by kernel_rfl

theorem generated_empty : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function()),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 9;}).bind(r)),9);assert.sameValue(r.get(5),9);" Program.dynamic = true :=
  by kernel_rfl

theorem dynamic_weak : accepted "var k={};var m=new WeakMap();assert.sameValue(m.getOrInsertComputed(k,new Function()),undefined);assert.sameValue(m.has(k),true);" Program.dynamic = true :=
  by kernel_rfl

theorem wrong_mode : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function()),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 9;}).bind(r)),9);assert.sameValue(r.get(5),9);" Program.both = false :=
  by kernel_rfl

theorem reject_body : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function('return 1')),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 9;}).bind(r)),9);assert.sameValue(r.get(5),9);" Program.dynamic = false :=
  by kernel_rfl

theorem reject_extra_dynamic : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function()),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 9;}).bind(r)),9);assert.sameValue(r.get(5),9);var k={};var m=new WeakMap();assert.sameValue(m.getOrInsertComputed(k,new Function()),undefined);assert.sameValue(m.has(k),true);" Program.dynamic = false :=
  by kernel_rfl

theorem wrong_bound : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function()),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 7;}).bind(r)),9);assert.sameValue(r.get(5),9);" Program.dynamic = false :=
  by kernel_rfl

theorem unbound_owner : accepted "var r=new Map();assert.sameValue(r.getOrInsertComputed(8,new Function()),undefined);assert.sameValue(r.getOrInsertComputed(5,(function(){return 9;}).bind(z)),9);assert.sameValue(r.get(5),9);" Program.dynamic = false :=
  by kernel_rfl

theorem invalid_no_log : accepted "var seq=[];var bad=[undefined,true,-0];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`bad ${item}`));},`${typeof item} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol.for('x'),()=>seq.push('bad'));},'failure');assert.compareArray(seq,[]);" Program.helpers = true :=
  by kernel_rfl

theorem invalid_other : accepted "var seq=[];var bad=[null,1n,'a'];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`bad ${item}`));},`${typeof item} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol.for('x'),()=>seq.push('bad'));},'failure');assert.compareArray(seq,[]);" Program.helpers = true :=
  by kernel_rfl

theorem invalid_held : accepted "var seq=[];var bad=[undefined,true,-0];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`bad ${item}`));},`${typeof item} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol('x'),()=>seq.push('bad'));},'failure');assert.compareArray(seq,[]);" Program.helpers = false :=
  by kernel_rfl

theorem reject_effectful_label : accepted "var seq=[];var bad=[undefined,true,-0];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`bad ${item}`));},`${typeof call()} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol.for('x'),()=>seq.push('bad'));},'failure');assert.compareArray(seq,[]);" Program.helpers = false :=
  by kernel_rfl

theorem invalid_args : accepted "var seq=[];var bad=[undefined,true,-0];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`ok ${k}`));},`${typeof item} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol.for('x'),()=>seq.push('bad'));},'failure');assert.compareArray(seq,[]);" Program.helpers = false :=
  by kernel_rfl

theorem wrong_array : accepted "var seq=[];var bad=[undefined,true,-0];var d=new WeakMap();for(let item of bad){assert.throws(TypeError,function(){d.getOrInsertComputed(item,()=>seq.push(`bad ${item}`));},`${typeof item} failed`);}assert.throws(TypeError,function(){d.getOrInsertComputed(Symbol.for('x'),()=>seq.push('bad'));},'failure');assert.compareArray(bad,[]);" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.KeyedExtras

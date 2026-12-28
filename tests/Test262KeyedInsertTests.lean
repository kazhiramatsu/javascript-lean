import Test262KeyedInsert
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedInsert
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.Insert.locate_iff
#print axioms JsProof.Objects.Keyed.Insert.locate_none
#print axioms JsProof.Objects.Keyed.Insert.strong
#print axioms JsProof.Objects.Keyed.Insert.weak
#print axioms JsProof.Objects.Keyed.Insert.unchecked_weak
#print axioms JsProof.Objects.Keyed.Insert.validation
#print axioms JsProof.Objects.Keyed.Insert.receiver_first
#print axioms JsProof.Objects.Keyed.Insert.weak_key_first
#print axioms JsProof.Objects.Keyed.Insert.callback_before_lookup
#print axioms JsProof.Objects.Keyed.Insert.after_iff
#print axioms JsProof.Objects.Keyed.Insert.miss_iff
#print axioms JsProof.Objects.Keyed.Insert.run_iff
#print axioms JsProof.Objects.Keyed.Insert.Executes.unique
#print axioms JsProof.Objects.Keyed.Insert.Executes.rejection
#print axioms JsProof.Objects.Keyed.Insert.existing_key
#print axioms JsProof.Objects.Keyed.Insert.direct_append
#print axioms JsProof.Objects.Keyed.Insert.stored
#print axioms JsProof.Objects.Keyed.Insert.Called.finish
#print axioms JsProof.Objects.Keyed.Insert.Called.thrown
#print axioms JsProof.Objects.Keyed.Insert.Called.typeError
#print axioms JsProof.Objects.Keyed.Insert.Called.post_table
#print axioms JsProof.Objects.Keyed.Insert.Called.append
#print axioms JsProof.Objects.Keyed.Insert.Called.overwrite
#print axioms JsProof.Objects.Keyed.Insert.Called.observed
#print axioms JsProof.Objects.Keyed.Insert.zero_argument
#print axioms JsProof.Test262.KeyedInsert.lexAll
#print axioms JsProof.Test262.KeyedInsert.parse
#print axioms JsProof.Test262.KeyedInsert.Program.both
#print axioms JsProof.Test262.KeyedInsert.Program.helpers
#print axioms JsProof.Test262.KeyedInsert.Program.constructors
#print axioms JsProof.Test262.KeyedInsert.saved
#print axioms JsProof.Test262.KeyedInsert.select_iff
#print axioms JsProof.Test262.KeyedInsert.non_constructor
#print axioms JsProof.Test262.KeyedInsert.helper_false
#print axioms JsProof.Test262.KeyedInsert.check_sound
#print axioms JsProof.Test262.KeyedInsert.tested
#print axioms JsProof.Test262.KeyedInsert.metadata_sound
#print axioms JsProof.Test262.KeyedInsert.arguments_sound
#print axioms JsProof.Test262.KeyedInsert.construct_sound
#print axioms JsProof.Test262.KeyedInsert.bound
#print axioms JsProof.Test262.KeyedInsert.prepared
#print axioms JsProof.Test262.KeyedInsert.rejected
#print axioms JsProof.Test262.KeyedInsert.step_sound
#print axioms JsProof.Test262.KeyedInsert.sequence_sound
#print axioms JsProof.Test262.KeyedInsert.execute_sound
#print axioms JsProof.Test262.KeyedInsert.accept_sound
#print axioms JsProof.Test262.KeyedInsert.unique_helper
#print axioms JsProof.Test262.KeyedInsert.passBoth

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem test_metadata : accepted "verifyProperty(WeakMap.prototype.getOrInsertComputed,\"length\",{value:2,writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem test_wrongLength : accepted "verifyProperty(WeakMap.prototype.getOrInsertComputed,\"length\",{value:1,writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem test_wrongFlags : accepted "verifyProperty(WeakMap.prototype.getOrInsertComputed,\"length\",{value:2,writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem test_descriptor : accepted "assert.sameValue(typeof Map.prototype.getOrInsertComputed,\"function\");verifyProperty(Map.prototype,\"getOrInsertComputed\",{value:Map.prototype.getOrInsertComputed,writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem test_wrongObject : accepted "assert.sameValue(typeof Map.prototype.getOrInsertComputed,\"function\");verifyProperty(Map.prototype,\"getOrInsertComputed\",{value:WeakMap.prototype.getOrInsertComputed,writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem test_primordial : accepted "verifyPrimordialCallableProperty(WeakMap.prototype,\"getOrInsert\",\"getOrInsert\",2,{value:WeakMap.prototype.getOrInsert,writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem test_wrongName : accepted "verifyPrimordialCallableProperty(WeakMap.prototype,\"getOrInsert\",\"other\",2,{value:WeakMap.prototype.getOrInsert,writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem test_wrongHelper : accepted "verifyProperty(WeakMap.prototype.getOrInsertComputed,\"length\",{value:2,writable:false,enumerable:false,configurable:true});" Program.constructors = false :=
  by kernel_rfl

theorem test_localNew : accepted "assert.sameValue(isConstructor(Map.prototype.getOrInsertComputed),false);assert.throws(TypeError,()=>{let m=new Map();new m.getOrInsertComputed({},()=>9);});" Program.constructors = true :=
  by kernel_rfl

theorem test_outerNew : accepted "assert.sameValue(isConstructor(WeakMap.prototype.getOrInsert),false);var wm=new WeakMap();assert.throws(TypeError,()=>{new wm.getOrInsert();});" Program.constructors = true :=
  by kernel_rfl

theorem test_ctorAnswer : accepted "assert.sameValue(isConstructor(WeakMap.prototype.getOrInsert),true);var wm=new WeakMap();assert.throws(TypeError,()=>{new wm.getOrInsert();});" Program.constructors = false :=
  by kernel_rfl

theorem test_ctorOwner : accepted "assert.sameValue(isConstructor(WeakMap.prototype.getOrInsert),false);var wm=new Map();assert.throws(TypeError,()=>{new wm.getOrInsert();});" Program.constructors = false :=
  by kernel_rfl

theorem test_primitive : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(false,{},()=>7);});" Program.both = true :=
  by kernel_rfl

theorem test_interned : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(Symbol.for('registered'),{},()=>7);});" Program.both = true :=
  by kernel_rfl

theorem test_wrongLine : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(false,{},()\n=>7);});" Program.both = false :=
  by kernel_rfl

theorem test_arrowNotInvoked : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(false,{},null);});" Program.both = true :=
  by kernel_rfl

theorem test_wrongStage : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(map,{},null);});" Program.both = false :=
  by kernel_rfl

theorem test_slotAbsent : accepted "assert.throws(TypeError,function(){var wm=new WeakMap();wm.getOrInsert.call(WeakMap.prototype, {},42);});" Program.both = true :=
  by kernel_rfl

theorem test_instance : accepted "assert.throws(TypeError,function(){Map.prototype.getOrInsert.call(new WeakMap(),11,42);});" Program.both = true :=
  by kernel_rfl

theorem test_mismatched : accepted "var set=new Set();assert.throws(TypeError,function(){Map.prototype.getOrInsertComputed.call(set,4,()=>3);});var m=new Map();assert.throws(TypeError,function(){m.getOrInsertComputed.call(set,3,()=>7);});" Program.both = true :=
  by kernel_rfl

theorem test_validReceiver : accepted "assert.throws(TypeError,function(){Map.prototype.getOrInsert.call(new Map(),11,42);});" Program.both = false :=
  by kernel_rfl

theorem test_missing : accepted "assert.throws(TypeError,function(){Map.prototype.getOrInsert.call(absent,11,42);});" Program.both = false :=
  by kernel_rfl

theorem test_extra : accepted "var map=new WeakMap();assert.throws(TypeError,function(){map.getOrInsertComputed.call(false,{},()=>7);});unexpected" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.KeyedInsert

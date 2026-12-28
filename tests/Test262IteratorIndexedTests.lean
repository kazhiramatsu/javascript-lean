import Test262IteratorIndexed
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Indexed.pair_fields
#print axioms JsProof.Objects.Iteration.Indexed.packed
#print axioms JsProof.Objects.Iteration.Indexed.emitted
#print axioms JsProof.Objects.Iteration.Indexed.distinct_pair
#print axioms JsProof.Objects.Iteration.Indexed.select_iff
#print axioms JsProof.Objects.Iteration.Indexed.key_never_reads
#print axioms JsProof.Objects.Iteration.Indexed.step_iff
#print axioms JsProof.Objects.Iteration.Indexed.Step.unique
#print axioms JsProof.Objects.Iteration.Indexed.ended
#print axioms JsProof.Objects.Iteration.Indexed.cannot_restart
#print axioms JsProof.Objects.Iteration.Indexed.after_exhaustion
#print axioms JsProof.Objects.Iteration.Indexed.key_effect
#print axioms JsProof.Objects.Iteration.Indexed.selected_index
#print axioms JsProof.Objects.Iteration.Indexed.get_data
#print axioms JsProof.Objects.Iteration.Indexed.measured
#print axioms JsProof.Objects.Iteration.Indexed.plain_length
#print axioms JsProof.Objects.Iteration.Indexed.plain_element
#print axioms JsProof.Objects.Iteration.Indexed.before_or_after
#print axioms JsProof.Objects.Iteration.Indexed.pure_editions
#print axioms JsProof.Objects.Iteration.Indexed.pure_step
#print axioms JsProof.Test262.IteratorIndexed.installed
#print axioms JsProof.Test262.IteratorIndexed.shared
#print axioms JsProof.Test262.IteratorIndexed.method_read
#print axioms JsProof.Test262.IteratorIndexed.loaned
#print axioms JsProof.Test262.IteratorIndexed.allocated
#print axioms JsProof.Test262.IteratorIndexed.invoked
#print axioms JsProof.Test262.IteratorIndexed.method_found
#print axioms JsProof.Test262.IteratorIndexed.requested
#print axioms JsProof.Test262.IteratorIndexed.unbranded
#print axioms JsProof.Test262.IteratorIndexed.moved
#print axioms JsProof.Test262.IteratorIndexed.agreed
#print axioms JsProof.Test262.IteratorIndexed.pushed
#print axioms JsProof.Test262.IteratorIndexed.push_after_end
#print axioms JsProof.Test262.IteratorIndexed.nested
#print axioms JsProof.Test262.IteratorIndexed.observed
#print axioms JsProof.Test262.IteratorIndexed.steps_iff
#print axioms JsProof.Test262.IteratorIndexed.nullish
#print axioms JsProof.Test262.IteratorIndexed.failures_iff
#print axioms JsProof.Test262.IteratorIndexed.unbranded_child
#print axioms JsProof.Test262.IteratorIndexed.parent_of
#print axioms JsProof.Test262.IteratorIndexed.compared
#print axioms JsProof.Test262.IteratorIndexed.run_iff
#print axioms JsProof.Test262.IteratorIndexed.check_iff
#print axioms JsProof.Test262.IteratorIndexed.Passed.unique
#print axioms JsProof.Test262.IteratorIndexed.passBoth
#print axioms JsProof.Test262.IteratorIndexed.lexAll
#print axioms JsProof.Test262.IteratorIndexed.parse
#print axioms JsProof.Test262.IteratorIndexed.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem pairs : accepted "var array=[];var iterator=array.entries();var result;array.push(false);result=iterator.next();assert.sameValue(result.value[0],0);assert.sameValue(result.value[1],false);assert.sameValue(result.value.length,2);assert.sameValue(result.done,false);result=iterator.next();array.push(true);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);" = true :=
  by kernel_rfl

theorem indices : accepted "var array=[undefined,3n];var iterator=array.keys();var result;result=iterator.next();result=iterator.next();assert.sameValue(result.value,1);" = true :=
  by kernel_rfl

theorem signed : accepted "var array=[5,-0,NaN];var iterator=array[Symbol.iterator]();var result;iterator.next();result=iterator.next();assert.sameValue(result.value,-0);result=iterator.next();assert.sameValue(result.value,NaN);" = true :=
  by kernel_rfl

theorem nullish_inputs : accepted "assert.throws(TypeError,function(){Array.prototype[Symbol.iterator].call(null);});assert.throws(TypeError,function(){Array.prototype[Symbol.iterator].call(undefined);});" = true :=
  by kernel_rfl

theorem invalid_child : accepted "var array=[false];var iterator=array.values();var object=Object.create(iterator);assert.throws(TypeError,function(){object.next();});" = true :=
  by kernel_rfl

theorem symbol : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());var iter=[][Symbol.iterator]();assert.sameValue(Object.getPrototypeOf(iter),ArrayIteratorProto,'ok');" = true :=
  by kernel_rfl

theorem borrow : accepted "var obj={length:null};var iter=Array.prototype.keys.call(obj);var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue(Object.getPrototypeOf(iter),ArrayIteratorProto,'ok');" = true :=
  by kernel_rfl

theorem not_restart : accepted "var array=[];var iterator=array.entries();var result;array.push(false);result=iterator.next();assert.sameValue(result.value[0],0);assert.sameValue(result.value[1],false);assert.sameValue(result.value.length,2);assert.sameValue(result.done,false);result=iterator.next();array.push(true);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,false);" = false :=
  by kernel_rfl

theorem invalid_value : accepted "var array=[undefined,3n];var iterator=array.keys();var result;result=iterator.next();result=iterator.next();assert.sameValue(result.value,3);" = false :=
  by kernel_rfl

theorem zero_sign : accepted "var array=[5,-0,NaN];var iterator=array[Symbol.iterator]();var result;iterator.next();result=iterator.next();assert.sameValue(result.value,0);result=iterator.next();assert.sameValue(result.value,NaN);" = false :=
  by kernel_rfl

theorem not_nullish : accepted "assert.throws(TypeError,function(){Array.prototype[Symbol.iterator].call(42);});" = false :=
  by kernel_rfl

theorem wrong_method : accepted "var array=[];var iterator=array.values();var result;array.push(false);result=iterator.next();assert.sameValue(result.value[0],0);assert.sameValue(result.value[1],false);assert.sameValue(result.value.length,2);assert.sameValue(result.done,false);result=iterator.next();array.push(true);result=iterator.next();assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);" = false :=
  by kernel_rfl

theorem mixed_source : accepted "var array=[false];var iterator=array.values();var object=Object.create(iterator);assert.throws(TypeError,function(){iterator.next();});" = false :=
  by kernel_rfl

theorem trailing : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());var iter=[][Symbol.iterator]();assert.sameValue(Object.getPrototypeOf(iter),ArrayIteratorProto,'ok');iter.next();" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorIndexed

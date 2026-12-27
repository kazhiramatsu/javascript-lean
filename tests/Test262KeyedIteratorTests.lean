import Test262KeyedIterator
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.seek_iff
#print axioms JsProof.Objects.Keyed.seek_none
#print axioms JsProof.Objects.Keyed.First.split
#print axioms JsProof.Objects.Keyed.advance_iff
#print axioms JsProof.Objects.Keyed.Advanced.progress
#print axioms JsProof.Objects.Keyed.exhausted_stays
#print axioms JsProof.Objects.Keyed.next_after_append
#print axioms JsProof.Objects.Keyed.Advanced.empty
#print axioms JsProof.Objects.Keyed.Advanced.cons
#print axioms JsProof.Objects.Keyed.visits_iff
#print axioms JsProof.Objects.Keyed.visits_all
#print axioms JsProof.Objects.Keyed.visits_count
#print axioms JsProof.Objects.Keyed.clear_ends
#print axioms JsProof.Objects.Keyed.delete_next
#print axioms JsProof.Objects.Keyed.appended_after_pause
#print axioms JsProof.Test262.KeyedIterator.lexAll
#print axioms JsProof.Test262.KeyedIterator.parse
#print axioms JsProof.Test262.KeyedIterator.Program.both
#print axioms JsProof.Test262.KeyedIterator.result_shape
#print axioms JsProof.Test262.KeyedIterator.set_alias
#print axioms JsProof.Test262.KeyedIterator.map_distinct
#print axioms JsProof.Test262.KeyedIterator.stored
#print axioms JsProof.Test262.KeyedIterator.other_stored
#print axioms JsProof.Test262.KeyedIterator.make_iff
#print axioms JsProof.Test262.KeyedIterator.allocated
#print axioms JsProof.Test262.KeyedIterator.payload_iff
#print axioms JsProof.Test262.KeyedIterator.pack_iff
#print axioms JsProof.Test262.KeyedIterator.advance_iff
#print axioms JsProof.Test262.KeyedIterator.next_iff
#print axioms JsProof.Test262.KeyedIterator.Packed.unchanged
#print axioms JsProof.Test262.KeyedIterator.binding_tables
#print axioms JsProof.Test262.KeyedIterator.Resumed.tables
#print axioms JsProof.Test262.KeyedIterator.Advanced.cursor
#print axioms JsProof.Test262.KeyedIterator.inspect_iff
#print axioms JsProof.Test262.KeyedIterator.observe_iff
#print axioms JsProof.Test262.KeyedIterator.aliases_iff
#print axioms JsProof.Test262.KeyedIterator.parent_iff
#print axioms JsProof.Test262.KeyedIterator.step_iff
#print axioms JsProof.Test262.KeyedIterator.steps_iff
#print axioms JsProof.Test262.KeyedIterator.run_iff
#print axioms JsProof.Test262.KeyedIterator.check_iff
#print axioms JsProof.Test262.KeyedIterator.Passed.unique
#print axioms JsProof.Test262.KeyedIterator.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem empty_again : accepted "var a=new Map();var it=a.values();var r=it.next();a.set(1,2);r=it.next();assert.sameValue(r.done,true);assert.sameValue(r.value,undefined);" = true :=
  by kernel_rfl

theorem added_during_pause : accepted "var a=new Set([0]);var it=a.values();it.next();a.add(3);var r=it.next();assert.sameValue(r.value,3);" = true :=
  by kernel_rfl

theorem preserve_index : accepted "var m=new Map([[1,'a'],[2,'b'],[3,'c']]);var it=m.entries();it.next();m.delete(2);var r=it.next();assert.sameValue(r.value[0],3);assert.sameValue(r.value[1],'c');assert.sameValue(r.value.length,2);" = true :=
  by kernel_rfl

theorem clear_add : accepted "var a=new Set([1,2]);var it=a.entries();it.next();a.clear();a.add(7);var r=it.next();assert.sameValue(r.value[0],7);assert.sameValue(r.value[1],7);" = true :=
  by kernel_rfl

theorem independent : accepted "var a=new Map([[0,1]]);var it1=a.values();var it2=a.keys();var r;it1.next();r=it2.next();assert.sameValue(r.value,0);" = true :=
  by kernel_rfl

theorem original_reference : accepted "var a=new Set([1]);var it=a.values();a=new Set([2]);var r=it.next();assert.sameValue(r.value,1);" = true :=
  by kernel_rfl

theorem set_aliases : accepted "assert.sameValue(Set.prototype.keys,Set.prototype.values);" = true :=
  by kernel_rfl

theorem map_prototype : accepted "assert.sameValue(Object.getPrototypeOf(new WeakMap()),WeakMap.prototype);" = true :=
  by kernel_rfl

theorem distinct_methods : accepted "assert.sameValue(Map.prototype.keys,Map.prototype.values);" = false :=
  by kernel_rfl

theorem wrong_realm : accepted "assert.sameValue(Object.getPrototypeOf(new Map()),Set.prototype);" = false :=
  by kernel_rfl

theorem wrong_key : accepted "var a=new Map([[1,2]]);var it=a.keys();var r=it.next();assert.sameValue(r.value,2);" = false :=
  by kernel_rfl

theorem weak_iterator : accepted "var a=new WeakSet();var it=a.keys();var r=it.next();assert.sameValue(r.done,true);" = false :=
  by kernel_rfl

theorem done_index : accepted "var a=new Set();var it=a.entries();var r=it.next();assert.sameValue(r.value[0],undefined);" = false :=
  by kernel_rfl
end JsProof.Test262.KeyedIterator

import Test262KeyedTable
import Test262KeyedTableSymbols
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.size_elements
#print axioms JsProof.Objects.Keyed.lookup_write
#print axioms JsProof.Objects.Keyed.lookup_write_other
#print axioms JsProof.Objects.Keyed.lookup_erase_other
#print axioms JsProof.Objects.Keyed.append_fresh
#print axioms JsProof.Objects.Keyed.erase_absent
#print axioms JsProof.Objects.Keyed.existing
#print axioms JsProof.Objects.Keyed.clear_result
#print axioms JsProof.Objects.Keyed.empty_valid
#print axioms JsProof.Objects.Keyed.key_fixed
#print axioms JsProof.Objects.Keyed.Valid.write
#print axioms JsProof.Objects.Keyed.Valid.erase
#print axioms JsProof.Objects.Keyed.valid_clear
#print axioms JsProof.Objects.Keyed.Valid.lookup
#print axioms JsProof.Objects.Keyed.Valid.absent
#print axioms JsProof.Objects.Keyed.Valid.reinsert
#print axioms JsProof.Objects.Keyed.Valid.duplicate_set
#print axioms JsProof.Objects.Keyed.size_append
#print axioms JsProof.Objects.Keyed.insert_counts
#print axioms JsProof.Objects.Keyed.existing_counts
#print axioms JsProof.Objects.Keyed.run_iff
#print axioms JsProof.Objects.Keyed.Executes.deterministic
#print axioms JsProof.Objects.Keyed.Executes.preserves
#print axioms JsProof.Objects.Keyed.store_observed
#print axioms JsProof.Objects.Keyed.ineligible
#print axioms JsProof.Objects.Keyed.erased_absent
#print axioms JsProof.Objects.Keyed.entry_iff
#print axioms JsProof.Objects.Keyed.consume_iff
#print axioms JsProof.Objects.Keyed.Consumes.preserves
#print axioms JsProof.Objects.Keyed.Consumes.size_le
#print axioms JsProof.Test262.KeyedTable.lexAll
#print axioms JsProof.Test262.KeyedTable.parse
#print axioms JsProof.Test262.KeyedTable.Program.both
#print axioms JsProof.Test262.KeyedTable.prepare_iff
#print axioms JsProof.Test262.KeyedTable.saved
#print axioms JsProof.Test262.KeyedTable.other_saved
#print axioms JsProof.Test262.KeyedTable.bound_iff
#print axioms JsProof.Test262.KeyedTable.allocated
#print axioms JsProof.Test262.KeyedTable.dense_own
#print axioms JsProof.Test262.KeyedTable.collected_iff
#print axioms JsProof.Test262.KeyedTable.verify_iff
#print axioms JsProof.Test262.KeyedTable.stream_iff
#print axioms JsProof.Test262.KeyedTable.Reads.count
#print axioms JsProof.Test262.KeyedTable.fill_iff
#print axioms JsProof.Test262.KeyedTable.Filled.valid
#print axioms JsProof.Test262.KeyedTable.Filled.bound
#print axioms JsProof.Test262.KeyedTable.entry_gets
#print axioms JsProof.Test262.KeyedTable.allocate_iff
#print axioms JsProof.Test262.KeyedTable.build_iff
#print axioms JsProof.Test262.KeyedTable.Built.allocated
#print axioms JsProof.Test262.KeyedTable.Built.fresh
#print axioms JsProof.Test262.KeyedTable.construct_iff
#print axioms JsProof.Test262.KeyedTable.Constructed.valid
#print axioms JsProof.Test262.KeyedTable.base_iff
#print axioms JsProof.Test262.KeyedTable.locate_iff
#print axioms JsProof.Test262.KeyedTable.Located.getter_call
#print axioms JsProof.Test262.KeyedTable.receiver_iff
#print axioms JsProof.Test262.KeyedTable.select_iff
#print axioms JsProof.Test262.KeyedTable.invoke_iff
#print axioms JsProof.Test262.KeyedTable.call_iff
#print axioms JsProof.Test262.KeyedTable.Invoked.enter
#print axioms JsProof.Test262.KeyedTable.Invoked.frame
#print axioms JsProof.Test262.KeyedTable.Invoked.invalid
#print axioms JsProof.Test262.KeyedTable.Invoked.valid
#print axioms JsProof.Test262.KeyedTable.chain_iff
#print axioms JsProof.Test262.KeyedTable.eval_iff
#print axioms JsProof.Test262.KeyedTable.normal_iff
#print axioms JsProof.Test262.KeyedTable.belongs_iff
#print axioms JsProof.Test262.KeyedTable.Chained.failure
#print axioms JsProof.Test262.KeyedTable.Evaluates.failure
#print axioms JsProof.Test262.KeyedTable.raises_iff
#print axioms JsProof.Test262.KeyedTable.step_iff
#print axioms JsProof.Test262.KeyedTable.interned
#print axioms JsProof.Test262.KeyedTable.interned_invalid
#print axioms JsProof.Test262.KeyedTable.local_valid
#print axioms JsProof.Test262.KeyedTable.fresh_distinct
#print axioms JsProof.Test262.KeyedTable.well_known_valid
#print axioms JsProof.Test262.KeyedTable.live_local
#print axioms JsProof.Test262.KeyedTable.live_registered
#print axioms JsProof.Test262.KeyedTable.steps_iff
#print axioms JsProof.Test262.KeyedTable.run_iff
#print axioms JsProof.Test262.KeyedTable.check_iff
#print axioms JsProof.Test262.KeyedTable.Passed.unique
#print axioms JsProof.Test262.KeyedTable.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem zero_sign : accepted "var m=new Map([[-0,3]]);assert.sameValue(m.get(+0),3);assert.sameValue(m.size,1);" = true :=
  by kernel_rfl

theorem missing_pair : accepted "class M extends Map {} var a=new M([{'x':1}]);assert(a.has(undefined));assert.sameValue(a.get(undefined),undefined);" = true :=
  by kernel_rfl

theorem weak_class : accepted "class WS extends WeakSet {} const o={};var s=new WS();assert.sameValue(s.add(o),s);assert(s.has(o));" = true :=
  by kernel_rfl

theorem call_base : accepted "var a=new Set();var b=new Set();a.add.call(b,1);assert(!a.has(1));assert(b.has(1));" = true :=
  by kernel_rfl

theorem weak_invalid : accepted "var m=new WeakMap();assert.throws(TypeError,function(){m.set(Symbol.for('r'),1);});assert(!m.has(Symbol.for('r')));" = true :=
  by kernel_rfl

theorem symbol_identity : accepted "var a=Symbol('q');var s=new WeakSet([a,Symbol.hasInstance]);assert(!s.has(Symbol('q')));assert(s.has(Symbol.hasInstance));" = true :=
  by kernel_rfl

theorem type_boundary : accepted "const k=3n;var s=new Set([3,k]);s.add(NaN)\nassert.sameValue(s.size,3);assert(s.has(NaN));" = true :=
  by kernel_rfl

theorem ordered : accepted "var m=new Map();assert.sameValue(m.set(2,3).get(2),m.get(2));m.clear();assert(!m.delete(2));" = true :=
  by kernel_rfl

theorem links : accepted "var m=new WeakMap();assert(m instanceof WeakMap);assert.sameValue(Object.getPrototypeOf(m),WeakMap.prototype);" = true :=
  by kernel_rfl

theorem same_object : accepted "var a={};var s=new Set([a,a]);assert.sameValue(s.size,2);" = false :=
  by kernel_rfl

theorem wrong_throws : accepted "var s=new WeakSet();assert.throws(TypeError,function(){s.add(Symbol());});" = false :=
  by kernel_rfl

theorem crossed : accepted "var s=new Set();var a=new Map();assert.throws(TypeError,function(){s.add.call(a,1);});" = false :=
  by kernel_rfl

theorem wrong_this : accepted "var a=new Set();var b=new Set();a.add.call(b,1);assert(a.has(1));" = false :=
  by kernel_rfl

theorem unsafe_tail : accepted "var s=new Set();assert(!s.has(0));s.size=0;" = false :=
  by kernel_rfl

theorem bad_asi : accepted "var s=new Set();s.add(1) assert(s.has(1));" = false :=
  by kernel_rfl

theorem const_error : accepted "const o={};o={};assert.sameValue(o,o);" = false :=
  by kernel_rfl

theorem proto_def : accepted "var s=new Set([{'__proto__':1}]);assert.sameValue(s.size,1);" = false :=
  by kernel_rfl

theorem false_truth : accepted "assert(1);" = false :=
  by kernel_rfl
end JsProof.Test262.KeyedTable

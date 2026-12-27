import Test262KeyedBrand
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedBrand
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.canonical_number_iff
#print axioms JsProof.Objects.Keyed.canonical_iff
#print axioms JsProof.Objects.Keyed.canonical_idempotent
#print axioms JsProof.Objects.Keyed.eligible_iff
#print axioms JsProof.Objects.Keyed.eligible_fixed
#print axioms JsProof.Objects.Keyed.weak_key
#print axioms JsProof.Objects.Keyed.strong_key
#print axioms JsProof.Objects.Keyed.zeros
#print axioms JsProof.Objects.Keyed.object_identity
#print axioms JsProof.Objects.Keyed.has_slot_iff
#print axioms JsProof.Objects.Keyed.before_body
#print axioms JsProof.Objects.Keyed.accepted
#print axioms JsProof.Objects.Keyed.before_iff
#print axioms JsProof.Objects.Keyed.crossed
#print axioms JsProof.Objects.Keyed.primitive
#print axioms JsProof.Test262.KeyedBrand.lexAll
#print axioms JsProof.Test262.KeyedBrand.parse
#print axioms JsProof.Test262.KeyedBrand.Program.both
#print axioms JsProof.Test262.KeyedBrand.Item.inhabited
#print axioms JsProof.Test262.KeyedBrand.Item.classified
#print axioms JsProof.Test262.KeyedBrand.blocks_iff
#print axioms JsProof.Test262.KeyedBrand.Blocks.every_state
#print axioms JsProof.Test262.KeyedBrand.works
#print axioms JsProof.Test262.KeyedBrand.resolve_iff
#print axioms JsProof.Test262.KeyedBrand.validate_iff
#print axioms JsProof.Test262.KeyedBrand.run_iff
#print axioms JsProof.Test262.KeyedBrand.execute_iff
#print axioms JsProof.Test262.KeyedBrand.check_iff
#print axioms JsProof.Test262.KeyedBrand.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def checks (body : String) := "assert.throws(TypeError,function(){" ++ body ++ ";});"
def lookup (k : String) := "var descriptor=Object.getOwnPropertyDescriptor(" ++
  k ++ ".prototype,'size');"

theorem before_adder : accepted (checks "WeakSet.prototype.add.call(new Set(),false)") = true :=
  by kernel_rfl
theorem same_brand : accepted (checks "WeakSet.prototype.add.call(new WeakSet(),false)") = false :=
  by kernel_rfl
theorem before_callback : accepted (checks "Map.prototype.forEach.call(new WeakMap(),42)") =
    true := by kernel_rfl
theorem correct_callback_brand : accepted (checks "Map.prototype.forEach.call(new Map(),0)") =
    false := by kernel_rfl
theorem local_inherited : accepted (checks "var m=new WeakMap();m.set.call(Map.prototype,{},0)") =
    true := by kernel_rfl
theorem absent_method : accepted (checks "var m=new WeakMap();m.clear.call(false)") =
    false := by kernel_rfl
theorem absent_getter : accepted (lookup "WeakSet" ++ checks "descriptor.get.call(1)") =
    false := by kernel_rfl
theorem size_control : accepted (lookup "Map" ++ "var m=new Map();descriptor.get.call(m);" ++
    checks "descriptor.get.call(new WeakSet())") = true := by kernel_rfl
theorem wrong_control : accepted (lookup "Map" ++ "var m=new Set();descriptor.get.call(m);" ++
    checks "descriptor.get.call(new WeakSet())") = false := by kernel_rfl
theorem direct_size : accepted (checks "Map.prototype.size.call(false)") = false := by kernel_rfl
theorem foreign : accepted ("var s=new Set();" ++ checks "s.add.call(undefined,'x')" ++
    checks "s.add.call(Set.prototype,0)") = true := by kernel_rfl
theorem shadow : accepted ("var s=new Set();" ++
    checks "var s=new WeakSet();s.add.call(new Set(),{})") = true := by kernel_rfl
theorem same_shadow : accepted ("var s=new Set();" ++
    checks "var s=new WeakSet();s.add.call(new WeakSet(),{})") = false := by kernel_rfl
theorem bad_var : accepted (checks "z.forEach.call(false,function(){})") = false := by kernel_rfl
theorem mutates : accepted (checks "Map.prototype.set.call([],sideEffect(),0)") = false :=
  by kernel_rfl
theorem symbol : accepted (checks "Set.prototype.add.call(Symbol(),0)") = true := by kernel_rfl
theorem state_kept : accepted (checks "var map=new Set();map.keys.call(1)" ++
    checks "map.keys.call(false)") = false := by kernel_rfl
theorem trailing : accepted (checks "Set.prototype.has.call('',0)" ++ "throw 1;") = false :=
  by kernel_rfl
end JsProof.Test262.KeyedBrand

import Test262TypedArrayBrand
import Test262Reflexivity

/-! Independent slot, allocation, dispatch and unsupported-input controls. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayBrands.Examples
open Objects TypedArrays

private def view (n : Option Nat) : View := ⟨.uint16,42,2,n⟩

private def snapshot (n : Option Nat) (size : Capacity) : Witness := ⟨43,view n,size⟩

theorem tracking_tail : (snapshot none (.live 7)).length = some 2 ∧
    (snapshot none (.live 7)).byteLength = 4 := ⟨rfl,rfl⟩

theorem fixed_short : (snapshot (some 3) (.live 7)).length = none ∧
    (snapshot (some 3) (.live 7)).byteOffset = 0 := ⟨rfl,rfl⟩

theorem exact_end : (snapshot (some 0) (.live 2)).length = some 0 ∧
    (snapshot (some 0) (.live 2)).byteOffset = 2 := ⟨rfl,rfl⟩

theorem beyond_end : (snapshot (some 0) (.live 1)).length = none := rfl

theorem regrowth : (snapshot (some 3) (.live 8)).length = some 3 := rfl

theorem detached_zero :
    (Witness.mk 43 ⟨.float64,42,0,some 0⟩ .detached).length = none ∧
    (Witness.mk 43 ⟨.float64,42,0,some 0⟩ (.live 0)).length = some 0 := ⟨rfl,rfl⟩

private def lost : Store := {objects := [.buffer .detached,.typed (view none)]}

theorem detached_check : enter lost (.object 43) [] .validate = some (.fail .bounds) := rfl

theorem detached_slot : enter lost (.object 43) [] .slot = none := rfl

theorem detached_name :
    enter lost (.object 43) [] .tag = some (.returned (string "Uint16Array")) := rfl

theorem detached_buffer :
    enter lost (.object 43) [] .buffer = some (.returned (.object 42)) := rfl

theorem detached_offset : enter lost (.object 43) [] .byteOffset =
    some (.returned (number 0)) := rfl

theorem comparison_precedes_check :
    enter lost (.object 43) [number 1] .comparator = some (.fail .comparator) := rfl

theorem comparison_then_check :
    enter lost (.object 43) [.undef] .comparator = some (.fail .bounds) := rfl

theorem callable_not_constructible :
    (Store.mk [.concise] 0 []).callable (.object 42) = true ∧
    (Store.mk [.concise] 0 []).constructible (.object 42) = false := ⟨rfl,rfl⟩

private def inspectScript (source : String) : Option (List Observation × Nat) := do
  let .ok ts := lexAll source | none
  let program ← parse ts
  let (trace,h) ← run {} program
  return (trace,h.objects.length)

theorem absent_call_skips_args :
    inspectScript "var f=TypedArray.prototype.findlast;assert.throws(TypeError,function(){f.call({},new Int8Array(1));});" =
      some ([.fail .reference],0) := by kernel_rfl

theorem absent_direct_evaluates_args :
    inspectScript "var f=TypedArray.prototype.findlast;assert.throws(TypeError,function(){f({},new Int8Array(1));});" =
      some ([.fail .callable],3) := by kernel_rfl

theorem present_method_checks_receiver :
    inspectScript "var f=TypedArray.prototype.findLast;assert.throws(TypeError,function(){f.call({},new Int8Array(1));});" =
      some ([.fail .slot],3) := by kernel_rfl

theorem abstract_factory_distinct :
    inspectScript "var f=TypedArray.from;assert.throws(TypeError,function(){f([]);});assert.throws(TypeError,function(){TypedArray.from([]);});" =
      some ([.fail .constructor,.fail .abstractBody],2) := by kernel_rfl

theorem generic_body_deferred :
    inspectScript "var f=TypedArray.prototype.toString;assert.throws(TypeError,function(){f.call([]);});" =
      none := by kernel_rfl

theorem branded_body_deferred :
    inspectScript "var f=TypedArray.prototype.values;assert.throws(TypeError,function(){f.call(new Int8Array());});" =
      none := by kernel_rfl

theorem symbol_spelling :
    inspectScript "var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'[Symbol.toStringTag]').get;assert.sameValue(g(),undefined);" =
      none := by kernel_rfl

theorem no_double_definition :
    inspectScript "var f=TypedArray.prototype.set;var f=TypedArray.prototype.map;assert.sameValue(typeof f,'function');" =
      none := by kernel_rfl

theorem no_undeclared :
    inspectScript "var f=TypedArray.prototype.set;assert.throws(TypeError,function(){f.call(missing);});" =
      none := by kernel_rfl

theorem no_invalid_data_view :
    inspectScript "var f=TypedArray.prototype.set;assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(0),0,1));});" =
      none := by kernel_rfl

theorem no_bad_argument :
    inspectScript "var f=TypedArray.prototype.sort;assert.throws(TypeError,function(){f.call({},unavailable);});" =
      none := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Examples

#print axioms JsProof.Test262.TypedArrayBrands.Examples.tracking_tail
#print axioms JsProof.Test262.TypedArrayBrands.Examples.fixed_short
#print axioms JsProof.Test262.TypedArrayBrands.Examples.exact_end
#print axioms JsProof.Test262.TypedArrayBrands.Examples.beyond_end
#print axioms JsProof.Test262.TypedArrayBrands.Examples.regrowth
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_zero
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_check
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_slot
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_name
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_buffer
#print axioms JsProof.Test262.TypedArrayBrands.Examples.detached_offset
#print axioms JsProof.Test262.TypedArrayBrands.Examples.comparison_precedes_check
#print axioms JsProof.Test262.TypedArrayBrands.Examples.comparison_then_check
#print axioms JsProof.Test262.TypedArrayBrands.Examples.callable_not_constructible
#print axioms JsProof.Test262.TypedArrayBrands.Examples.absent_call_skips_args
#print axioms JsProof.Test262.TypedArrayBrands.Examples.absent_direct_evaluates_args
#print axioms JsProof.Test262.TypedArrayBrands.Examples.present_method_checks_receiver
#print axioms JsProof.Test262.TypedArrayBrands.Examples.abstract_factory_distinct
#print axioms JsProof.Test262.TypedArrayBrands.Examples.generic_body_deferred
#print axioms JsProof.Test262.TypedArrayBrands.Examples.branded_body_deferred
#print axioms JsProof.Test262.TypedArrayBrands.Examples.symbol_spelling
#print axioms JsProof.Test262.TypedArrayBrands.Examples.no_double_definition
#print axioms JsProof.Test262.TypedArrayBrands.Examples.no_undeclared
#print axioms JsProof.Test262.TypedArrayBrands.Examples.no_invalid_data_view
#print axioms JsProof.Test262.TypedArrayBrands.Examples.no_bad_argument

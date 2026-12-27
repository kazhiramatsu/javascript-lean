import Test262TypedArrayConstructor
import Test262Reflexivity

/-! A successful parse alone cannot supply an intrinsic address. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConstructors.Examples
open Objects

private def picked (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let program ← parse ts
  return program.select.isSome

theorem method_mismatch : picked "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{new TypedArray.prototype.filter();});" = some false := by kernel_rfl

theorem unknown_local : picked "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new w.map();});" = some false := by kernel_rfl

theorem unknown_key : picked "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.other();});" = some false := by kernel_rfl

theorem static_shadow : picked "assert.sameValue(isConstructor(TypedArray.of),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.of();});" = some false := by kernel_rfl

theorem getter : picked "assert.sameValue(isConstructor(TypedArray.prototype.length),false);assert.throws(TypeError,()=>{new TypedArray.prototype.length();});" = some false := by kernel_rfl

theorem abstract_constructor : picked "assert.sameValue(isConstructor(TypedArray.prototype.constructor),false);assert.throws(TypeError,()=>{new TypedArray.prototype.constructor();});" = some false := by kernel_rfl

theorem not_global : picked "assert.sameValue(isConstructor(Missing.map),false);assert.throws(TypeError,()=>{new Missing.map();});" = some false := by kernel_rfl

theorem missing_probe : picked "assert.sameValue(isConstructor(TypedArray.prototype.missing),false);assert.throws(TypeError,()=>{new TypedArray.prototype.missing();});" = some false := by kernel_rfl

theorem disjoint_iterator : picked "assert.sameValue(isConstructor(TypedArray.prototype.keys),false);assert.throws(TypeError,()=>{new TypedArray.prototype[Symbol.iterator]();});" = some false := by kernel_rfl

theorem changed_base : picked "assert.sameValue(isConstructor(TypedArray.prototype.values),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.prototype.values();});" = some false := by kernel_rfl

theorem local_ctor : picked "assert.sameValue(isConstructor(TypedArray.prototype.values),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.constructor();});" = some false := by kernel_rfl

theorem order :
    evaluate 43 [.single (.number false 0),.actual .arrow,.actual .array,.actual (.literal .null)] =
      ([.array 43 [.number (.ofNat 0)],.closure .arrow 44,.array 45 [],.datum .null],46) := rfl

theorem zero_separate :
    (Argument.single (.number false 0)).run 12 ≠ Constructors.Argument.one.run 12 := by
  intro eq
  have values : Values.Number.ofNat 0 = Values.Number.ofNat 1 := by
    have fst := congrArg Prod.fst eq
    change Constructors.Actual.array 12 [.number (.ofNat 0)] =
      Constructors.Actual.array 12 [.number (.ofNat 1)] at fst
    have same := (Constructors.Actual.array.inj fst).2
    exact Values.Datum.number.inj (List.cons.inj same).1
  exact (by decide : Values.Number.ofNat 0 ≠ Values.Number.ofNat 1) values

end JsProof.Test262.TypedArrayConstructors.Examples

#print axioms JsProof.Test262.TypedArrayConstructors.Examples.method_mismatch
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.unknown_local
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.unknown_key
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.static_shadow
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.getter
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.abstract_constructor
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.not_global
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.missing_probe
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.disjoint_iterator
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.changed_base
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.local_ctor
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.order
#print axioms JsProof.Test262.TypedArrayConstructors.Examples.zero_separate

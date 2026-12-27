import Test262TypedArrayConstructor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConstructors.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem view_Int8Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.values),false);assert.throws(TypeError,()=>{let x=new Int8Array(0);new x.values();});"# = some true := by kernel_rfl

theorem view_Uint8Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.findLast),false);assert.throws(TypeError,()=>{let x=new Uint8Array(1);new x.findLast(()=>{});});"# = some true := by kernel_rfl

theorem view_Uint8ClampedArray : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.sort),false);assert.throws(TypeError,()=>{let x=new Uint8ClampedArray(2);new x.sort(function(){});});"# = some true := by kernel_rfl

theorem view_Int16Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.toString),false);assert.throws(TypeError,()=>{let x=new Int16Array(3);new x.toString('x');});"# = some true := by kernel_rfl

theorem view_Uint16Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.reduce),false);assert.throws(TypeError,()=>{let x=new Uint16Array(4);new x.reduce(()=>{},[]);});"# = some true := by kernel_rfl

theorem view_Int32Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.set),false);assert.throws(TypeError,()=>{let x=new Int32Array(5);new x.set([0],0);});"# = some true := by kernel_rfl

theorem view_Uint32Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.copyWithin),false);assert.throws(TypeError,()=>{let x=new Uint32Array(6);new x.copyWithin(0,1,2);});"# = some true := by kernel_rfl

theorem view_Float16Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.some),false);assert.throws(TypeError,()=>{let x=new Float16Array(7);new x.some(true);});"# = some true := by kernel_rfl

theorem view_Float32Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.with),false);assert.throws(TypeError,()=>{let x=new Float32Array(8);new x.with(0,1);});"# = some true := by kernel_rfl

theorem view_Float64Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.reverse),false);assert.throws(TypeError,()=>{let x=new Float64Array(9);new x.reverse({});});"# = some true := by kernel_rfl

theorem view_BigInt64Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.keys),false);assert.throws(TypeError,()=>{let x=new BigInt64Array(10);new x.keys(1n);});"# = some true := by kernel_rfl

theorem view_BigUint64Array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.toReversed),false);assert.throws(TypeError,()=>{let x=new BigUint64Array(11);new x.toReversed(undefined);});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayConstructors.Controls

#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Int8Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Uint8Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Uint8ClampedArray
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Int16Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Uint16Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Int32Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Uint32Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Float16Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Float32Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_Float64Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_BigInt64Array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.view_BigUint64Array

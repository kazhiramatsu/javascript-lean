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

theorem direct_from : checked r#"assert.sameValue(isConstructor(TypedArray.from),false);assert.throws(TypeError,()=>{new TypedArray.from([]);});"# = some true := by kernel_rfl

theorem direct_bad_from : checked r#"assert.sameValue(isConstructor(TypedArray.from),true);assert.throws(TypeError,()=>{new TypedArray.from([]);});"# = some false := by kernel_rfl

theorem direct_of : checked r#"assert.sameValue(isConstructor(TypedArray.of),false);assert.throws(TypeError,()=>{new TypedArray.of(1,2,3);});"# = some true := by kernel_rfl

theorem direct_bad_of : checked r#"assert.sameValue(isConstructor(TypedArray.of),true);assert.throws(TypeError,()=>{new TypedArray.of(1,2,3);});"# = some false := by kernel_rfl

theorem direct_generic : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.toString),false);assert.throws(TypeError,()=>{new TypedArray.prototype.toString({});});"# = some true := by kernel_rfl

theorem direct_bad_generic : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.toString),true);assert.throws(TypeError,()=>{new TypedArray.prototype.toString({});});"# = some false := by kernel_rfl

theorem direct_copy : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.copyWithin),false);assert.throws(TypeError,()=>{new TypedArray.prototype.copyWithin(0,1,2);});"# = some true := by kernel_rfl

theorem direct_bad_copy : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.copyWithin),true);assert.throws(TypeError,()=>{new TypedArray.prototype.copyWithin(0,1,2);});"# = some false := by kernel_rfl

theorem direct_arrow : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{new TypedArray.prototype.map(()=>{});});"# = some true := by kernel_rfl

theorem direct_bad_arrow : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.map),true);assert.throws(TypeError,()=>{new TypedArray.prototype.map(()=>{});});"# = some false := by kernel_rfl

theorem direct_array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.set),false);assert.throws(TypeError,()=>{new TypedArray.prototype.set([0],0);});"# = some true := by kernel_rfl

theorem direct_bad_array : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.set),true);assert.throws(TypeError,()=>{new TypedArray.prototype.set([0],0);});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConstructors.Controls

#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_from
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_from
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_of
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_of
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_generic
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_generic
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_copy
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_copy
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_arrow
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_arrow
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_array
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.direct_bad_array

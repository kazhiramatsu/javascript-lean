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

theorem alias_alias : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.values),false);assert.throws(TypeError,()=>{new TypedArray.prototype[Symbol.iterator]();});"# = some true := by kernel_rfl

theorem alias_wrong_alias : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.values),true);assert.throws(TypeError,()=>{new TypedArray.prototype[Symbol.iterator]();});"# = some false := by kernel_rfl

theorem alias_reverse : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),false);assert.throws(TypeError,()=>{new TypedArray.prototype.values();});"# = some true := by kernel_rfl

theorem alias_wrong_reverse : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),true);assert.throws(TypeError,()=>{new TypedArray.prototype.values();});"# = some false := by kernel_rfl

theorem alias_symbol : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),false);assert.throws(TypeError,()=>{new TypedArray.prototype[Symbol.iterator]();});"# = some true := by kernel_rfl

theorem alias_wrong_symbol : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),true);assert.throws(TypeError,()=>{new TypedArray.prototype[Symbol.iterator]();});"# = some false := by kernel_rfl

theorem alias_instance : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.values),false);assert.throws(TypeError,()=>{let v=new Int8Array(0);new v[Symbol.iterator]();});"# = some true := by kernel_rfl

theorem alias_wrong_instance : checked r#"assert.sameValue(isConstructor(TypedArray.prototype.values),true);assert.throws(TypeError,()=>{let v=new Int8Array(0);new v[Symbol.iterator]();});"# = some false := by kernel_rfl

theorem alias_read : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),false);assert.throws(TypeError,()=>{let v=new Int8Array(0);new v.values();});"# = some true := by kernel_rfl

theorem alias_wrong_read : checked r#"assert.sameValue(isConstructor(TypedArray.prototype[Symbol.iterator]),true);assert.throws(TypeError,()=>{let v=new Int8Array(0);new v.values();});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConstructors.Controls

#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_alias
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_wrong_alias
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_reverse
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_wrong_reverse
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_symbol
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_wrong_symbol
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_instance
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_wrong_instance
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_read
#print axioms JsProof.Test262.TypedArrayConstructors.Controls.alias_wrong_read

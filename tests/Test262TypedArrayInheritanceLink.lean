import Test262TypedArrayInheritance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayInheritance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem link_u8 : checked r#"assert.sameValue(Object.getPrototypeOf(Uint8Array),TypedArray);"# = some true := by kernel_rfl

theorem link_bi : checked r#"assert.sameValue(Object.getPrototypeOf(BigInt64Array.prototype),TypedArray.prototype);"# = some true := by kernel_rfl

theorem link_clamp : checked r#"assert.sameValue(Object.getPrototypeOf(Uint8ClampedArray),TypedArray.prototype);"# = some false := by kernel_rfl

theorem link_u32 : checked r#"assert.sameValue(Object.getPrototypeOf(Uint32Array.prototype),TypedArray);"# = some false := by kernel_rfl

theorem link_f32 : checked r#"assert.sameValue(Object.getPrototypeOf(Float32Array),TypedArray);"# = some true := by kernel_rfl

theorem link_f64 : checked r#"assert.sameValue(Object.getPrototypeOf(Float64Array.prototype),TypedArray.prototype);"# = some true := by kernel_rfl

theorem link_signed : checked r#"assert.sameValue(Object.getPrototypeOf(Int16Array),TypedArray.prototype);"# = some false := by kernel_rfl

theorem link_big : checked r#"assert.sameValue(Object.getPrototypeOf(BigUint64Array.prototype),TypedArray);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayInheritance.Controls

#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_u8
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_bi
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_clamp
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_u32
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_f32
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_f64
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_signed
#print axioms JsProof.Test262.TypedArrayInheritance.Controls.link_big

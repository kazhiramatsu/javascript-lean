import Test262TypedArrayConcrete
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConcrete.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem width_i8 : checked r#"assert.sameValue(Int8Array.BYTES_PER_ELEMENT,1);verifyNotEnumerable(Int8Array,'BYTES_PER_ELEMENT');verifyNotWritable(Int8Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Int8Array,'BYTES_PER_ELEMENT');"# = some true := by kernel_rfl

theorem width_i8_fail : checked r#"assert.sameValue(Int8Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Int8Array,'BYTES_PER_ELEMENT');verifyNotWritable(Int8Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Int8Array,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_u16 : checked r#"assert.sameValue(Uint16Array.prototype.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Uint16Array.prototype,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array.prototype,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array.prototype,'BYTES_PER_ELEMENT');"# = some true := by kernel_rfl

theorem width_u16_fail : checked r#"assert.sameValue(Uint16Array.prototype.BYTES_PER_ELEMENT,3);verifyNotEnumerable(Uint16Array.prototype,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array.prototype,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array.prototype,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_u32 : checked r#"assert.sameValue(Uint32Array.BYTES_PER_ELEMENT,4);verifyNotEnumerable(Uint32Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint32Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint32Array,'BYTES_PER_ELEMENT');"# = some true := by kernel_rfl

theorem width_u32_fail : checked r#"assert.sameValue(Uint32Array.BYTES_PER_ELEMENT,5);verifyNotEnumerable(Uint32Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint32Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint32Array,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_big : checked r#"assert.sameValue(BigUint64Array.prototype.BYTES_PER_ELEMENT,8);verifyNotEnumerable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');verifyNotWritable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');verifyNotConfigurable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');"# = some true := by kernel_rfl

theorem width_big_fail : checked r#"assert.sameValue(BigUint64Array.prototype.BYTES_PER_ELEMENT,9);verifyNotEnumerable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');verifyNotWritable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');verifyNotConfigurable(BigUint64Array.prototype,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_writable : checked r#"assert.sameValue(Float64Array.BYTES_PER_ELEMENT,8);verifyNotEnumerable(Float64Array,'BYTES_PER_ELEMENT');verifyWritable(Float64Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Float64Array,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_visible : checked r#"assert.sameValue(Uint8Array.BYTES_PER_ELEMENT,1);verifyEnumerable(Uint8Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint8Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint8Array,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_deletable : checked r#"assert.sameValue(Int32Array.prototype.BYTES_PER_ELEMENT,4);verifyNotEnumerable(Int32Array.prototype,'BYTES_PER_ELEMENT');verifyNotWritable(Int32Array.prototype,'BYTES_PER_ELEMENT');verifyConfigurable(Int32Array.prototype,'BYTES_PER_ELEMENT');"# = some false := by kernel_rfl

theorem width_value : checked r#"verifyProperty(Int8Array.prototype,'BYTES_PER_ELEMENT',{enumerable:false,configurable:false,writable:false,value:1});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayConcrete.Controls

#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_i8
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_i8_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_u16
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_u16_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_u32
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_u32_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_big
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_big_fail
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_writable
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_visible
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_deletable
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.width_value

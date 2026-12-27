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

theorem getter_buffer : checked r#"assert.throws(TypeError,function(){Uint32Array.prototype.buffer;});"# = some true := by kernel_rfl

theorem getter_length : checked r#"assert.throws(TypeError,function(){BigUint64Array.prototype.length;});"# = some true := by kernel_rfl

theorem getter_size : checked r#"assert.throws(TypeError,function(){Float32Array.prototype.byteLength;});"# = some true := by kernel_rfl

theorem getter_offset : checked r#"assert.throws(TypeError,function(){Int16Array.prototype.byteOffset;});"# = some true := by kernel_rfl

theorem getter_normal : checked r#"assert.throws(TypeError,function(){Int8Array.prototype[Symbol.toStringTag];});"# = some false := by kernel_rfl

theorem getter_wrong : checked r#"assert.throws(RangeError,function(){Uint16Array.prototype.buffer;});"# = some false := by kernel_rfl

theorem getter_mismatch : checked r#"assert.throws(RangeError,function(){BigInt64Array.prototype.byteLength;});"# = some false := by kernel_rfl

theorem getter_double : checked r#"assert.sameValue(typeof Int8Array,'function');assert.throws(TypeError,function(){Float64Array.prototype.buffer;});"# = some true := by kernel_rfl

theorem getter_earlier : checked r#"assert.sameValue(typeof Uint16Array,'object');assert.throws(TypeError,function(){BigUint64Array.prototype.buffer;});"# = some false := by kernel_rfl

theorem getter_later : checked r#"assert.sameValue(typeof BigInt64Array,'function');assert.throws(RangeError,function(){Float64Array.prototype.length;});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConcrete.Controls

#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_buffer
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_length
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_size
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_offset
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_normal
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_wrong
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_mismatch
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_double
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_earlier
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.getter_later

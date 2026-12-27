import Test262TypedArrayBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayBrands.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem getter_length : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'length').get;var v=new Int8Array(4);assert.sameValue(g.call(v),4);"# = some true := by kernel_rfl

theorem getter_wrong_length : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'length').get;var v=new Int8Array(4);assert.sameValue(g.call(v),3);"# = some false := by kernel_rfl

theorem getter_missing_length : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'length').get;assert.throws(TypeError,function(){g.call({});});"# = some true := by kernel_rfl

theorem getter_byteLength : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteLength').get;var v=new Int8Array(4);assert.sameValue(g.call(v),4);"# = some true := by kernel_rfl

theorem getter_wrong_byteLength : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteLength').get;var v=new Int8Array(4);assert.sameValue(g.call(v),0);"# = some false := by kernel_rfl

theorem getter_missing_byteLength : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteLength').get;assert.throws(TypeError,function(){g.call({});});"# = some true := by kernel_rfl

theorem getter_byteOffset : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteOffset').get;var v=new Int8Array(4);assert.sameValue(g.call(v),0);"# = some true := by kernel_rfl

theorem getter_wrong_byteOffset : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteOffset').get;var v=new Int8Array(4);assert.sameValue(g.call(v),-0);"# = some false := by kernel_rfl

theorem getter_missing_byteOffset : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'byteOffset').get;assert.throws(TypeError,function(){g.call({});});"# = some true := by kernel_rfl

theorem getter_buffer : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer').get;var v=new Int8Array(4);assert.sameValue(g.call(v),v.buffer);"# = some true := by kernel_rfl

theorem getter_buffer_fresh : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer').get;var v=new Int8Array(4);assert.sameValue(g.call(v),new ArrayBuffer(4));"# = some false := by kernel_rfl

theorem getter_buffer_same_size : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer').get;var v=new Int8Array(4);var y=new Int8Array(4);assert.sameValue(g.call(v),y.buffer);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_length
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_wrong_length
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_missing_length
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_byteLength
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_wrong_byteLength
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_missing_byteLength
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_byteOffset
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_wrong_byteOffset
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_missing_byteOffset
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_buffer
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_buffer_fresh
#print axioms JsProof.Test262.TypedArrayBrands.Controls.getter_buffer_same_size

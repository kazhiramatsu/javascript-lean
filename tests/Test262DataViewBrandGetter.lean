import Test262DataViewBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewBrand.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem getter_buffer : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'buffer').get;assert.throws(TypeError,()=>g.call([]));assert.throws(TypeError,function(){g.call(Symbol('a'));});"# = some true := by kernel_rfl

theorem getter_buffer_live : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'buffer').get;assert.throws(TypeError,function(){g.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem getter_buffer_expected : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'buffer').get;assert.throws(RangeError,function(){g.call(null);});"# = some false := by kernel_rfl

theorem getter_offset : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteOffset').get;assert.throws(TypeError,()=>g.call([]));assert.throws(TypeError,function(){g.call(Symbol('a'));});"# = some true := by kernel_rfl

theorem getter_offset_live : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteOffset').get;assert.throws(TypeError,function(){g.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem getter_offset_expected : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteOffset').get;assert.throws(RangeError,function(){g.call(null);});"# = some false := by kernel_rfl

theorem getter_count : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteLength').get;assert.throws(TypeError,()=>g.call([]));assert.throws(TypeError,function(){g.call(Symbol('a'));});"# = some true := by kernel_rfl

theorem getter_count_live : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteLength').get;assert.throws(TypeError,function(){g.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem getter_count_expected : checked r#"var g=Object.getOwnPropertyDescriptor(DataView.prototype,'byteLength').get;assert.throws(RangeError,function(){g.call(null);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBrand.Controls

#print axioms JsProof.Test262.DataViewBrand.Controls.getter_buffer
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_buffer_live
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_buffer_expected
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_offset
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_offset_live
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_offset_expected
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_count
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_count_live
#print axioms JsProof.Test262.DataViewBrand.Controls.getter_count_expected

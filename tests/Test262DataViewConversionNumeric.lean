import Test262DataViewConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem numeric_Int8_ok : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int8;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt8(0,x);assert.sameValue(view.getInt8(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Int8_null : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setInt8(0,x);assert.sameValue(view.getInt8(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Uint8_ok : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var q=ys[j];var out=view.setUint8(0,x);assert.sameValue(view.getUint8(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Uint8_null : checked r#"var b=new ArrayBuffer(1);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(view.getUint8(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Int16_ok : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Int16_null : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Uint16_ok : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint16;xs.forEach(function(x,j){var q=ys[j];var out=view.setUint16(0,x);assert.sameValue(view.getUint16(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Uint16_null : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint16;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint16(0,x);assert.sameValue(view.getUint16(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Int32_ok : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int32;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt32(0,x);assert.sameValue(view.getInt32(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Int32_null : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int32;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setInt32(0,x);assert.sameValue(view.getInt32(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Uint32_ok : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint32;xs.forEach(function(x,j){var q=ys[j];var out=view.setUint32(0,x);assert.sameValue(view.getUint32(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Uint32_null : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint32;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint32(0,x);assert.sameValue(view.getUint32(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Float16_ok : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float16;xs.forEach(function(x,j){var q=ys[j];var out=view.setFloat16(0,x);assert.sameValue(view.getFloat16(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Float16_null : checked r#"var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float16;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setFloat16(0,x);assert.sameValue(view.getFloat16(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Float32_ok : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float32;xs.forEach(function(x,j){var q=ys[j];var out=view.setFloat32(0,x);assert.sameValue(view.getFloat32(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Float32_null : checked r#"var b=new ArrayBuffer(4);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float32;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setFloat32(0,x);assert.sameValue(view.getFloat32(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

theorem numeric_Float64_ok : checked r#"var b=new ArrayBuffer(8);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float64;xs.forEach(function(x,j){var q=ys[j];var out=view.setFloat64(0,x);assert.sameValue(view.getFloat64(0),q);assert.sameValue(out,undefined);});"# = some true := by kernel_rfl

theorem numeric_Float64_null : checked r#"var b=new ArrayBuffer(8);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Float64;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setFloat64(0,x);assert.sameValue(view.getFloat64(0),q);assert.sameValue(out,null);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewConversion.Controls

#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int8_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int8_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint8_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint8_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int16_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int16_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint16_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint16_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int32_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Int32_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint32_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Uint32_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float16_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float16_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float32_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float32_null
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float64_ok
#print axioms JsProof.Test262.DataViewConversion.Controls.numeric_Float64_null

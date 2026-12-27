import Test262DataViewConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem value_shadow : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,b){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem helper_shadow : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var byteConversionValues=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem shadow_binding : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var view=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem shadow_assert : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var assert=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem index_input : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[x];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem column_missing : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8Clamped;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem column_wrong : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem read_wrong : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getUint16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem write_wrong : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt32(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem opposite_endian : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x,true);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem argument_index : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,j);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem offset_alias : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b,1);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem wrong_alias : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(bytes[1],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem extra_stmt : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];ys[j]=x;var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem extra_arg : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);},xs);" = false := by kernel_rfl

theorem message_effect : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q,view.setInt8(0,0));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem return_tail : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Int16;xs.forEach(function(x,j){var q=ys[j];var out=view.setInt16(0,x);assert.sameValue(view.getInt16(0),q);assert.sameValue(out,undefined);});throw 1;" = false := by kernel_rfl

theorem big_arrow_break : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()\n=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_equality : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x==undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_continue : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_number : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,Number(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_receiver : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(j)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_message : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(ReferenceError,()=>view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem big_early_call : accepted "var b=new ArrayBuffer(11);var view=new DataView(b);var xs=byteConversionValues.values;xs.forEach(function(x,j){if(x===undefined){assert.throws(TypeError,view.setBigInt64(0,BigInt(x)));return;}else if(!Number.isInteger(x)){assert.throws(RangeError,()=>view.setBigInt64(0,BigInt(x)));return;}var out=view.setBigInt64(0,BigInt(x));assert.sameValue(view.getBigInt64(0),BigInt(x));assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem alias_duplicate : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var view=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(view[0],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem alias_shadow : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var byteConversionValues=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(byteConversionValues[0],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem shadow_array : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var ArrayBuffer=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(ArrayBuffer[0],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem wrong_binding : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var eval;var q=ys[j];eval=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(eval,undefined);});" = false := by kernel_rfl

theorem rolled_index : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var j=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var out;var q=ys[j];out=view.setUint8(0,x);assert.sameValue(j[0],q);assert.sameValue(out,undefined);});" = false := by kernel_rfl

theorem shadow_number : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var Number;var q=ys[j];Number=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(Number,undefined);});" = false := by kernel_rfl

theorem shadow_view : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var view;var q=ys[j];view=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(view,undefined);});" = false := by kernel_rfl

theorem shadow_global : accepted "var b=new ArrayBuffer(2);var view=new DataView(b);var bytes=new Uint8Array(b);var xs=byteConversionValues.values;var ys=byteConversionValues.expected.Uint8;xs.forEach(function(x,j){var undefined;var q=ys[j];undefined=view.setUint8(0,x);assert.sameValue(bytes[0],q);assert.sameValue(undefined,undefined);});" = false := by kernel_rfl

end JsProof.Test262.DataViewConversion.Boundary

#print axioms JsProof.Test262.DataViewConversion.Boundary.value_shadow
#print axioms JsProof.Test262.DataViewConversion.Boundary.helper_shadow
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_binding
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_assert
#print axioms JsProof.Test262.DataViewConversion.Boundary.index_input
#print axioms JsProof.Test262.DataViewConversion.Boundary.column_missing
#print axioms JsProof.Test262.DataViewConversion.Boundary.column_wrong
#print axioms JsProof.Test262.DataViewConversion.Boundary.read_wrong
#print axioms JsProof.Test262.DataViewConversion.Boundary.write_wrong
#print axioms JsProof.Test262.DataViewConversion.Boundary.opposite_endian
#print axioms JsProof.Test262.DataViewConversion.Boundary.argument_index
#print axioms JsProof.Test262.DataViewConversion.Boundary.offset_alias
#print axioms JsProof.Test262.DataViewConversion.Boundary.wrong_alias
#print axioms JsProof.Test262.DataViewConversion.Boundary.extra_stmt
#print axioms JsProof.Test262.DataViewConversion.Boundary.extra_arg
#print axioms JsProof.Test262.DataViewConversion.Boundary.message_effect
#print axioms JsProof.Test262.DataViewConversion.Boundary.return_tail
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_arrow_break
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_equality
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_continue
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_number
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_receiver
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_message
#print axioms JsProof.Test262.DataViewConversion.Boundary.big_early_call
#print axioms JsProof.Test262.DataViewConversion.Boundary.alias_duplicate
#print axioms JsProof.Test262.DataViewConversion.Boundary.alias_shadow
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_array
#print axioms JsProof.Test262.DataViewConversion.Boundary.wrong_binding
#print axioms JsProof.Test262.DataViewConversion.Boundary.rolled_index
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_number
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_view
#print axioms JsProof.Test262.DataViewConversion.Boundary.shadow_global

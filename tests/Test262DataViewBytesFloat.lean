import Test262DataViewBytes
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewBytes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem float_half_even : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,1.00048828125);assert.sameValue(d.getUint16(0),0x3c00);"# = some true := by kernel_rfl

theorem float_half_even_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,1.00048828125);assert.sameValue(d.getUint16(0),0x3c01);"# = some false := by kernel_rfl

theorem float_half_up : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,1.00146484375);assert.sameValue(d.getUint16(0),0x3c02);"# = some true := by kernel_rfl

theorem float_half_up_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,1.00146484375);assert.sameValue(d.getUint16(0),0x3c01);"# = some false := by kernel_rfl

theorem float_half_top : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,65520);assert.sameValue(d.getFloat16(0),Infinity);"# = some true := by kernel_rfl

theorem float_half_top_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,65520);assert.sameValue(d.getFloat16(0),65504);"# = some false := by kernel_rfl

theorem float_half_sub : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.sameValue(d.getFloat16(0),5.960464477539063e-8);"# = some true := by kernel_rfl

theorem float_half_sub_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.sameValue(d.getFloat16(0),0);"# = some false := by kernel_rfl

theorem float_half_zero : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,-2.98023223876953125e-8);assert.sameValue(d.getFloat16(0),-0);"# = some true := by kernel_rfl

theorem float_half_zero_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0,-2.98023223876953125e-8);assert.sameValue(d.getFloat16(0),0);"# = some false := by kernel_rfl

theorem float_single : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat32(0,16777217);assert.sameValue(d.getFloat32(0),16777216);"# = some true := by kernel_rfl

theorem float_single_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat32(0,16777217);assert.sameValue(d.getFloat32(0),16777217);"# = some false := by kernel_rfl

theorem float_double : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat64(0,-0);assert.sameValue(d.getBigUint64(0),0x8000000000000000n);"# = some true := by kernel_rfl

theorem float_double_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat64(0,-0);assert.sameValue(d.getBigUint64(0),0n);"# = some false := by kernel_rfl

theorem float_double_sub : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,1n);assert.sameValue(d.getFloat64(0),Number.MIN_VALUE);"# = some true := by kernel_rfl

theorem float_double_sub_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,1n);assert.sameValue(d.getFloat64(0),0);"# = some false := by kernel_rfl

theorem float_nan : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x7e00);assert.sameValue(d.getFloat16(0),NaN);"# = some true := by kernel_rfl

theorem float_nan_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x7e00);assert.sameValue(d.getFloat16(0),Infinity);"# = some false := by kernel_rfl

theorem float_payload : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat32(0,NaN);e.setUint8(0,0xFF);assert.sameValue(d.getFloat32(0),NaN);"# = some true := by kernel_rfl

theorem float_payload_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat32(0,NaN);e.setUint8(0,0xFF);assert.sameValue(d.getFloat32(0),0);"# = some false := by kernel_rfl

theorem float_no_argument : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0);assert.sameValue(d.getFloat16(0),NaN);"# = some true := by kernel_rfl

theorem float_no_argument_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setFloat16(0);assert.sameValue(d.getFloat16(0),0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Controls

#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_even
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_even_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_up
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_up_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_top
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_top_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_sub
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_sub_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_zero
#print axioms JsProof.Test262.DataViewBytes.Controls.float_half_zero_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_single
#print axioms JsProof.Test262.DataViewBytes.Controls.float_single_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_double
#print axioms JsProof.Test262.DataViewBytes.Controls.float_double_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_double_sub
#print axioms JsProof.Test262.DataViewBytes.Controls.float_double_sub_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_nan
#print axioms JsProof.Test262.DataViewBytes.Controls.float_nan_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_payload
#print axioms JsProof.Test262.DataViewBytes.Controls.float_payload_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.float_no_argument
#print axioms JsProof.Test262.DataViewBytes.Controls.float_no_argument_wrong

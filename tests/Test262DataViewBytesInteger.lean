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

theorem integer_undef : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var result=d.setInt16(0,1);assert.sameValue(result,undefined);"# = some true := by kernel_rfl

theorem integer_undef_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var result=d.setInt16(0,1);assert.sameValue(result,1);"# = some false := by kernel_rfl

theorem integer_signed : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt16(0,65535.9);assert.sameValue(d.getInt16(0),-1);"# = some true := by kernel_rfl

theorem integer_signed_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt16(0,65535.9);assert.sameValue(d.getInt16(0),65535);"# = some false := by kernel_rfl

theorem integer_unsigned : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(0,-1.75);assert.sameValue(d.getUint32(0),4294967295);"# = some true := by kernel_rfl

theorem integer_unsigned_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint32(0,-1.75);assert.sameValue(d.getUint32(0),4294967294);"# = some false := by kernel_rfl

theorem integer_inf : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt32(0,-Infinity);assert.sameValue(d.getInt32(0),0);"# = some true := by kernel_rfl

theorem integer_inf_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt32(0,-Infinity);assert.sameValue(d.getInt32(0),-0);"# = some false := by kernel_rfl

theorem integer_neg_zero : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt8(0,-0);assert.sameValue(d.getInt8(0),0);"# = some true := by kernel_rfl

theorem integer_neg_zero_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt8(0,-0);assert.sameValue(d.getInt8(0),-0);"# = some false := by kernel_rfl

theorem integer_big : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigInt64(0,0x8000000000000000n);assert.sameValue(d.getBigInt64(0),-9223372036854775808n);"# = some true := by kernel_rfl

theorem integer_big_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigInt64(0,0x8000000000000000n);assert.sameValue(d.getBigInt64(0),9223372036854775808n);"# = some false := by kernel_rfl

theorem integer_wrap : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,-18446744073709551619n);assert.sameValue(d.getBigUint64(0),18446744073709551613n);"# = some true := by kernel_rfl

theorem integer_wrap_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,-18446744073709551619n);assert.sameValue(d.getBigUint64(0),3n);"# = some false := by kernel_rfl

theorem integer_cross : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,0x0102030405060708n,true);assert.sameValue(e.getUint32(5),0x06050403);"# = some true := by kernel_rfl

theorem integer_cross_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,0x0102030405060708n,true);assert.sameValue(e.getUint32(5),0x03040506);"# = some false := by kernel_rfl

theorem integer_bad_type : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,1n);assert.throws(TypeError,function(){d.setBigInt64(0,0);});"# = some true := by kernel_rfl

theorem integer_bad_type_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setBigUint64(0,1n);assert.throws(RangeError,function(){d.setBigInt64(0,0);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Controls

#print axioms JsProof.Test262.DataViewBytes.Controls.integer_undef
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_undef_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_signed
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_signed_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_unsigned
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_unsigned_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_inf
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_inf_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_neg_zero
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_neg_zero_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_big
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_big_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_wrap
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_wrap_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_cross
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_cross_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_bad_type
#print axioms JsProof.Test262.DataViewBytes.Controls.integer_bad_type_wrong

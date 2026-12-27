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

theorem conversion_offset : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var k={valueOf:function(){return 2;}};d.setInt8(k,37);assert.sameValue(u[5],37);"# = some true := by kernel_rfl

theorem conversion_offset_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var k={valueOf:function(){return 2;}};d.setInt8(k,37);assert.sameValue(u[5],0);"# = some false := by kernel_rfl

theorem conversion_fallback : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var k={toString(){return "3.9";}};d.setInt8(k,37);assert.sameValue(u[6],37);"# = some true := by kernel_rfl

theorem conversion_fallback_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);var k={toString(){return "3.9";}};d.setInt8(k,37);assert.sameValue(u[6],0);"# = some false := by kernel_rfl

theorem conversion_hook : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt8({[Symbol.toPrimitive](){return 2;}},37);assert.sameValue(u[5],37);"# = some true := by kernel_rfl

theorem conversion_hook_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setInt8({[Symbol.toPrimitive](){return 2;}},37);assert.sameValue(u[5],0);"# = some false := by kernel_rfl

theorem conversion_endian : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x1234,Object(false));assert.sameValue(u[3],0x34);"# = some true := by kernel_rfl

theorem conversion_endian_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x1234,Object(false));assert.sameValue(u[3],0x12);"# = some false := by kernel_rfl

theorem conversion_false : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x1234,-0);assert.sameValue(u[3],0x12);"# = some true := by kernel_rfl

theorem conversion_false_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,0x1234,-0);assert.sameValue(u[3],0x34);"# = some false := by kernel_rfl

theorem conversion_array : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(["2"],42);assert.sameValue(e.getUint8(5),42);"# = some true := by kernel_rfl

theorem conversion_array_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint8(["2"],42);assert.sameValue(e.getUint8(5),0);"# = some false := by kernel_rfl

theorem conversion_bigindex : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.throws(TypeError,function(){d.getUint16(Object(0n));});"# = some true := by kernel_rfl

theorem conversion_bigindex_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.throws(RangeError,function(){d.getUint16(Object(0n));});"# = some false := by kernel_rfl

theorem conversion_symbol : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.throws(TypeError,function(){d.getUint16(Symbol());});"# = some true := by kernel_rfl

theorem conversion_symbol_wrong : checked r#"var b=new ArrayBuffer(24);var d=new DataView(b,3,16);var e=new DataView(b);var u=new Uint8Array(b);d.setUint16(0,1);assert.throws(RangeError,function(){d.getUint16(Symbol());});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBytes.Controls

#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_offset
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_offset_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_fallback
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_fallback_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_hook
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_hook_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_endian
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_endian_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_false
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_false_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_array
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_array_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_bigindex
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_bigindex_wrong
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_symbol
#print axioms JsProof.Test262.DataViewBytes.Controls.conversion_symbol_wrong

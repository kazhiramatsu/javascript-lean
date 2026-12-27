import Test262DataViewShared
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewShared.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem memory_clean : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);"# = some true := by kernel_rfl

theorem memory_clean_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 1);"# = some false := by kernel_rfl

theorem memory_endian : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.sameValue(view.getInt32(1, true), 0x04030201);"# = some true := by kernel_rfl

theorem memory_endian_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.sameValue(view.getInt32(1, true), 0x01020304);"# = some false := by kernel_rfl

theorem memory_newest : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); view.setUint8(3, 7); assert.sameValue(view.getUint32(1), 0x01020704);"# = some true := by kernel_rfl

theorem memory_newest_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); view.setUint8(3, 7); assert.sameValue(view.getUint32(1), 0x01020304);"# = some false := by kernel_rfl

theorem memory_overlap : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); view.setUint16(0, 0xffee); assert.sameValue(view.getUint32(1), 0xee020304);"# = some true := by kernel_rfl

theorem memory_overlap_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); view.setUint16(0, 0xffee); assert.sameValue(view.getUint32(1), 0x01020304);"# = some false := by kernel_rfl

theorem memory_signed : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setInt16(4,-8); assert.sameValue(view.getInt8(5), -8);"# = some true := by kernel_rfl

theorem memory_signed_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setInt16(4,-8); assert.sameValue(view.getInt8(5), 248);"# = some false := by kernel_rfl

theorem memory_zero : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setFloat32(0,-0); assert.sameValue(view.getFloat32(0), -0);"# = some true := by kernel_rfl

theorem memory_zero_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setFloat32(0,-0); assert.sameValue(view.getFloat32(0), 0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewShared.Controls

#print axioms JsProof.Test262.DataViewShared.Controls.memory_clean
#print axioms JsProof.Test262.DataViewShared.Controls.memory_clean_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.memory_endian
#print axioms JsProof.Test262.DataViewShared.Controls.memory_endian_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.memory_newest
#print axioms JsProof.Test262.DataViewShared.Controls.memory_newest_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.memory_overlap
#print axioms JsProof.Test262.DataViewShared.Controls.memory_overlap_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.memory_signed
#print axioms JsProof.Test262.DataViewShared.Controls.memory_signed_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.memory_zero
#print axioms JsProof.Test262.DataViewShared.Controls.memory_zero_wrong

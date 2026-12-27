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

theorem alias_shift : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); view.setUint32(1, 0x01020304); assert.sameValue(offset.getUint32(0), 0x02030400);"# = some true := by kernel_rfl

theorem alias_shift_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); view.setUint32(1, 0x01020304); assert.sameValue(offset.getUint32(0), 0x01020304);"# = some false := by kernel_rfl

theorem alias_extent : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); assert.throws(RangeError, function(){ offset.getUint16(3); });"# = some true := by kernel_rfl

theorem alias_extent_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); assert.throws(TypeError, function(){ offset.getUint16(3); });"# = some false := by kernel_rfl

theorem alias_independent : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); var another=new SharedArrayBuffer(8); var second=new DataView(another); assert.sameValue(second.getUint8(1), 0);"# = some true := by kernel_rfl

theorem alias_independent_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); var another=new SharedArrayBuffer(8); var second=new DataView(another); assert.sameValue(second.getUint8(1), 1);"# = some false := by kernel_rfl

theorem alias_identity : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); assert.sameValue(offset.buffer, buf); assert.sameValue(offset.getInt8(0), 0);"# = some true := by kernel_rfl

theorem alias_identity_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var offset = new DataView(buf, 2, 4); assert.sameValue(offset.buffer, view); assert.sameValue(offset.getInt8(0), 0);"# = some false := by kernel_rfl

theorem alias_success : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.setUint8(1, -3), undefined); assert.sameValue(view.getUint8(1), 253);"# = some true := by kernel_rfl

theorem alias_success_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.setUint8(1, -3), 253); assert.sameValue(view.getUint8(1), 253);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewShared.Controls

#print axioms JsProof.Test262.DataViewShared.Controls.alias_shift
#print axioms JsProof.Test262.DataViewShared.Controls.alias_shift_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.alias_extent
#print axioms JsProof.Test262.DataViewShared.Controls.alias_extent_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.alias_independent
#print axioms JsProof.Test262.DataViewShared.Controls.alias_independent_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.alias_identity
#print axioms JsProof.Test262.DataViewShared.Controls.alias_identity_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.alias_success
#print axioms JsProof.Test262.DataViewShared.Controls.alias_success_wrong

import Test262DataViewDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem alias_length : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.byteLength;});"# = some true := by kernel_rfl

theorem alias_length_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.byteLength;});"# = some false := by kernel_rfl

theorem alias_offset : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.byteOffset;});"# = some true := by kernel_rfl

theorem alias_offset_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.byteOffset;});"# = some false := by kernel_rfl

theorem alias_buffer : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.sameValue(d.buffer,b);"# = some true := by kernel_rfl

theorem alias_buffer_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.sameValue(d.buffer,undefined);"# = some false := by kernel_rfl

theorem alias_via_view : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);let e=new DataView(b);$DETACHBUFFER(d.buffer);assert.throws(TypeError,function(){e.getInt16(0);});"# = some true := by kernel_rfl

theorem alias_via_view_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);let e=new DataView(b);$DETACHBUFFER(d.buffer);assert.throws(RangeError,function(){e.getInt16(0);});"# = some false := by kernel_rfl

theorem alias_distinct : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);let e=new DataView(new ArrayBuffer(9));$DETACHBUFFER(b);assert.sameValue(e.getBigUint64(1),0n);"# = some true := by kernel_rfl

theorem alias_distinct_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);let e=new DataView(new ArrayBuffer(9));$DETACHBUFFER(b);assert.sameValue(e.getBigUint64(1),0);"# = some false := by kernel_rfl

theorem alias_rebind : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);d=new DataView(new ArrayBuffer(8));assert.sameValue(d.getUint32(0),0);"# = some true := by kernel_rfl

theorem alias_rebind_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);d=new DataView(new ArrayBuffer(8));assert.sameValue(d.getUint32(0),-0);"# = some false := by kernel_rfl

theorem alias_second : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);let e=new DataView(new ArrayBuffer(0));$DETACHBUFFER(e.buffer);assert.throws(TypeError,function(){e.byteLength;});"# = some true := by kernel_rfl

theorem alias_second_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);let e=new DataView(new ArrayBuffer(0));$DETACHBUFFER(e.buffer);assert.throws(RangeError,function(){e.byteLength;});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDetach.Controls

#print axioms JsProof.Test262.DataViewDetach.Controls.alias_length
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_length_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_offset
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_offset_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_buffer
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_buffer_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_via_view
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_via_view_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_distinct
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_distinct_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_rebind
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_rebind_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_second
#print axioms JsProof.Test262.DataViewDetach.Controls.alias_second_wrong

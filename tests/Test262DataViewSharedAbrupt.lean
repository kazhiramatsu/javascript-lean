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

theorem abrupt_index : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(RangeError, function(){ view.getInt32(-1); });"# = some true := by kernel_rfl

theorem abrupt_index_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(TypeError, function(){ view.getInt32(-1); });"# = some false := by kernel_rfl

theorem abrupt_symbol : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.throws(TypeError, function(){ view.getInt32(Symbol()); });"# = some true := by kernel_rfl

theorem abrupt_symbol_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.throws(RangeError, function(){ view.getInt32(Symbol()); });"# = some false := by kernel_rfl

theorem abrupt_hook : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var hook={valueOf:function(){ throw new Test262Error(); }}; assert.throws(Test262Error, function(){ view.getInt32(hook); });"# = some true := by kernel_rfl

theorem abrupt_hook_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); var hook={valueOf:function(){ throw new Test262Error(); }}; assert.throws(TypeError, function(){ view.getInt32(hook); });"# = some false := by kernel_rfl

theorem abrupt_keeps_bytes : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(RangeError, function(){ view.setUint32(6, 99); }); assert.sameValue(view.getUint32(1), 0x01020304);"# = some true := by kernel_rfl

theorem abrupt_keeps_bytes_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(RangeError, function(){ view.setUint32(6, 99); }); assert.sameValue(view.getUint32(1), 1);"# = some false := by kernel_rfl

theorem abrupt_keeps_earlier : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(RangeError, function(){ view.setUint32(-1, 99); }); assert.sameValue(view.getUint8(1), 1);"# = some true := by kernel_rfl

theorem abrupt_keeps_earlier_wrong : checked r#"var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.setUint32(1, 0x01020304); assert.throws(RangeError, function(){ view.setUint32(-1, 99); }); assert.sameValue(view.getUint8(1), 0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewShared.Controls

#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_index
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_index_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_symbol
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_symbol_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_hook
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_hook_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_keeps_bytes
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_keeps_bytes_wrong
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_keeps_earlier
#print axioms JsProof.Test262.DataViewShared.Controls.abrupt_keeps_earlier_wrong

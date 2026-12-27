import Test262DataViewResize
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewResize.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem payload_preserve : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setUint16(2,258), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(2), 258); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem payload_preserve_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setUint16(2,258), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(2), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem payload_endian : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setUint16(0,258,true), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0,false), 513); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem payload_endian_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setUint16(0,258,true), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0,false), 258); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem payload_prefix : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setInt8(0,255), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint8(0), 255); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem payload_prefix_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setInt8(0,255), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint8(0), 1); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem payload_big : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.setBigUint64(0,22n), undefined); try { block.resize(8); } catch (_) {} assert.sameValue(view.getBigInt64(0), 22n); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem payload_big_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.setBigUint64(0,22n), undefined); try { block.resize(8); } catch (_) {} assert.sameValue(view.getBigInt64(0), 22); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewResize.Controls

#print axioms JsProof.Test262.DataViewResize.Controls.payload_preserve
#print axioms JsProof.Test262.DataViewResize.Controls.payload_preserve_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.payload_endian
#print axioms JsProof.Test262.DataViewResize.Controls.payload_endian_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.payload_prefix
#print axioms JsProof.Test262.DataViewResize.Controls.payload_prefix_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.payload_big
#print axioms JsProof.Test262.DataViewResize.Controls.payload_big_wrong

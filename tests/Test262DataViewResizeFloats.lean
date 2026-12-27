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

theorem floats_half : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat16(1,31), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getFloat16(1), 31); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem floats_half_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat16(1,31), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getFloat16(1), 32); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem floats_sign : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat32(0,-0), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getFloat32(0), -0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem floats_sign_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat32(0,-0), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getFloat32(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem floats_zero : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getFloat16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem floats_zero_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getFloat16(0), -0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem floats_double : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat64(0,192), undefined); try { block.resize(8); } catch (_) {} assert.sameValue(view.getFloat64(0), 192); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem floats_double_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.setFloat64(0,192), 0); try { block.resize(8); } catch (_) {} assert.sameValue(view.getFloat64(0), 192); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewResize.Controls

#print axioms JsProof.Test262.DataViewResize.Controls.floats_half
#print axioms JsProof.Test262.DataViewResize.Controls.floats_half_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.floats_sign
#print axioms JsProof.Test262.DataViewResize.Controls.floats_sign_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.floats_zero
#print axioms JsProof.Test262.DataViewResize.Controls.floats_zero_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.floats_double
#print axioms JsProof.Test262.DataViewResize.Controls.floats_double_wrong

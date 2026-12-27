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

theorem width_underlying_fits : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem width_underlying_fits_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = RangeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem width_operation_crosses : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = RangeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint32(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem width_operation_crosses_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint32(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem width_first_use : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint32(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem width_first_use_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint32(1), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem width_empty_boundary : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint8(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint8(0), 0); var wanted; try { block.resize(4); wanted = RangeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint8(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem width_empty_boundary_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint8(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint8(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint8(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewResize.Controls

#print axioms JsProof.Test262.DataViewResize.Controls.width_underlying_fits
#print axioms JsProof.Test262.DataViewResize.Controls.width_underlying_fits_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.width_operation_crosses
#print axioms JsProof.Test262.DataViewResize.Controls.width_operation_crosses_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.width_first_use
#print axioms JsProof.Test262.DataViewResize.Controls.width_first_use_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.width_empty_boundary
#print axioms JsProof.Test262.DataViewResize.Controls.width_empty_boundary_wrong

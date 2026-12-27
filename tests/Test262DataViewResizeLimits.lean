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

theorem setup_shape : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint32(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getInt32(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem setup_shape_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(4, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint32(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getInt32(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem setup_type : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.getBigInt64(0), 0n); try { block.resize(8); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem setup_type_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "object"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 8); try { block.resize(16); } catch (_) {} assert.sameValue(view.getBigInt64(0), 0n); try { block.resize(8); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem setup_zero : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem setup_zero_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 0, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(2); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem setup_wrong_kind : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setInt16(0,1), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getInt16(0), 1); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem setup_wrong_kind_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setInt16(0,1n), undefined); try { block.resize(5); } catch (_) {} assert.sameValue(view.getInt16(0), 1); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewResize.Controls

#print axioms JsProof.Test262.DataViewResize.Controls.setup_shape
#print axioms JsProof.Test262.DataViewResize.Controls.setup_shape_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.setup_type
#print axioms JsProof.Test262.DataViewResize.Controls.setup_type_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.setup_zero
#print axioms JsProof.Test262.DataViewResize.Controls.setup_zero_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.setup_wrong_kind
#print axioms JsProof.Test262.DataViewResize.Controls.setup_wrong_kind_wrong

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

theorem branch_refusal : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem branch_refusal_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem branch_over_limit : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(17); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem branch_over_limit_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(17); wanted = TypeError; } catch (_) { wanted = RangeError; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem branch_live : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(5); wanted = Test262Error; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem branch_live_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(5); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

theorem branch_mismatch : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, function() { view.setBigInt64(0,0); throw new Test262Error("normal"); });"# = some true := by kernel_rfl

theorem branch_mismatch_wrong : checked r#"assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = RangeError; } assert.throws(wanted, function() { view.setBigInt64(0,0); throw new Test262Error("normal"); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewResize.Controls

#print axioms JsProof.Test262.DataViewResize.Controls.branch_refusal
#print axioms JsProof.Test262.DataViewResize.Controls.branch_refusal_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.branch_over_limit
#print axioms JsProof.Test262.DataViewResize.Controls.branch_over_limit_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.branch_live
#print axioms JsProof.Test262.DataViewResize.Controls.branch_live_wrong
#print axioms JsProof.Test262.DataViewResize.Controls.branch_mismatch
#print axioms JsProof.Test262.DataViewResize.Controls.branch_mismatch_wrong

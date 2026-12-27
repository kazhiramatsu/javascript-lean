import Test262TypedArrayResize
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayResize.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem guard_method : checked r#"assert.sameValue(typeof TypedArray.prototype.some, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.some(() => 0n); try { block.resize(W * 3); } catch (_) {} view.some(() => 0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.some(() => 0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem guard_method_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.some, "object"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.some(() => 0n); try { block.resize(W * 3); } catch (_) {} view.some(() => 0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.some(() => 0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem guard_resize : checked r#"assert.sameValue(typeof TypedArray.prototype.findLast, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.findLast(() => 0); try { block.resize(W * 3); } catch (_) {} view.findLast(() => 0); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.findLast(() => 0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem guard_resize_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.findLast, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "number"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.findLast(() => 0); try { block.resize(W * 3); } catch (_) {} view.findLast(() => 0); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.findLast(() => 0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem guard_order : checked r#"assert.sameValue(typeof TypedArray.prototype.every, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.fill(0); try { block.resize(W * 3); } catch (_) {} view.reverse(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.join(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem guard_order_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.every, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.fill(0n); try { block.resize(W * 3); } catch (_) {} view.reverse(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.join(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem guard_mixed : checked r#"assert.sameValue(typeof TypedArray.prototype.filter, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithAllTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.filter(() => {}); try { block.resize(W * 3); } catch (_) {} view.filter(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.sort(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem guard_mixed_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.filter, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithAllTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.filter(() => {}); try { block.resize(W * 3); } catch (_) {} view.fill(0); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.sort(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayResize.Controls

#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_method
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_method_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_resize
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_resize_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_order
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_order_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_mixed
#print axioms JsProof.Test262.TypedArrayResize.Controls.guard_mixed_wrong

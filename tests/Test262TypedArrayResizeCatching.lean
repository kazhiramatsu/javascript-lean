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

theorem catching_negative : checked r#"assert.sameValue(typeof TypedArray.prototype.slice, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.slice(0); try { block.resize(W * 3); } catch (_) {} view.slice(0); var wanted; try { block.resize(W * 0 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.slice(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem catching_negative_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.slice, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.slice(0); try { block.resize(W * 3); } catch (_) {} view.slice(0); var wanted; try { block.resize(W * 0 - 1); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, () => { view.slice(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem catching_limit : checked r#"assert.sameValue(typeof TypedArray.prototype.values, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.values(); try { block.resize(W * 3); } catch (_) {} view.values(); var wanted; try { block.resize(W * 7); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.values(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem catching_limit_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.values, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.values(); try { block.resize(W * 3); } catch (_) {} view.values(); var wanted; try { block.resize(W * 7); wanted = TypeError; } catch (_) { wanted = RangeError; } assert.throws(wanted, () => { view.values(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem catching_no_alloc : checked r#"assert.sameValue(typeof TypedArray.prototype.join, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithAllTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 8); } catch (_) {} view.join(','); try { block.resize(W * 0 - 1); } catch (_) {} view.join(','); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.join(','); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem catching_no_alloc_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.join, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithAllTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 8); } catch (_) {} view.join(','); try { block.resize(W * 0 - 1); } catch (_) {} view.join(','); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, () => { view.join(','); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem catching_reuse : checked r#"assert.sameValue(typeof TypedArray.prototype.entries, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 4); } catch (_) {} view.entries(); try { block.resize(W * 3); } catch (_) {} view.entries(); var wanted; try { block.resize(W * 3); wanted = Test262Error; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.entries(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem catching_reuse_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.entries, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 4); } catch (_) {} view.entries(); try { block.resize(W * 3); } catch (_) {} view.entries(); var wanted; try { block.resize(W * 3); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.entries(); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayResize.Controls

#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_negative
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_negative_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_limit
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_limit_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_no_alloc
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_no_alloc_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_reuse
#print axioms JsProof.Test262.TypedArrayResize.Controls.catching_reuse_wrong

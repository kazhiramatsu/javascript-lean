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

theorem convert_map : checked r#"assert.sameValue(typeof TypedArray.prototype.map, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.map(() => 0n); try { block.resize(W * 3); } catch (_) {} view.map(() => 0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => 0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem convert_map_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.map, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.map(() => {}); try { block.resize(W * 3); } catch (_) {} view.map(() => 0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => 0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem convert_number : checked r#"assert.sameValue(typeof TypedArray.prototype.map, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.map(() => {}); try { block.resize(W * 3); } catch (_) {} view.map(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem convert_number_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.map, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.map(() => {}); try { block.resize(W * 3); } catch (_) {} view.map(() => 0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem convert_fill : checked r#"assert.sameValue(typeof TypedArray.prototype.fill, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.fill(0n); try { block.resize(W * 3); } catch (_) {} view.fill(0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.fill(0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem convert_fill_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.fill, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.fill(0); try { block.resize(W * 3); } catch (_) {} view.fill(0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.fill(0n); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem convert_live : checked r#"assert.sameValue(typeof TypedArray.prototype.lastIndexOf, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.lastIndexOf(0n); try { block.resize(W * 3); } catch (_) {} view.lastIndexOf(0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, () => { view.map(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem convert_live_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.lastIndexOf, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.lastIndexOf(0n); try { block.resize(W * 3); } catch (_) {} view.lastIndexOf(0n); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayResize.Controls

#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_map
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_map_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_number
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_number_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_fill
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_fill_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_live
#print axioms JsProof.Test262.TypedArrayResize.Controls.convert_live_wrong

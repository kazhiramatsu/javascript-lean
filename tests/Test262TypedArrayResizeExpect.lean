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

theorem expect_success : checked r#"assert.sameValue(typeof TypedArray.prototype.forEach, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.forEach(() => {}); try { block.resize(W * 3); } catch (_) {} view.forEach(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.forEach(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem expect_success_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.forEach, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.forEach(() => {}); try { block.resize(W * 3); } catch (_) {} view.forEach(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = RangeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.forEach(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem expect_failure : checked r#"assert.sameValue(typeof TypedArray.prototype.indexOf, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.indexOf(0); try { block.resize(W * 3); } catch (_) {} view.indexOf(0); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.indexOf(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem expect_failure_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.indexOf, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.indexOf(0); try { block.resize(W * 3); } catch (_) {} view.indexOf(0); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = TypeError; } assert.throws(wanted, () => { view.indexOf(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem expect_normal : checked r#"assert.sameValue(typeof TypedArray.prototype.at, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.at(0); try { block.resize(W * 3); } catch (_) {} view.at(0); var wanted; try { block.resize(W * 4); wanted = Test262Error; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.at(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem expect_normal_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.at, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.at(0); try { block.resize(W * 3); } catch (_) {} view.at(0); var wanted; try { block.resize(W * 4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.at(0); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

theorem expect_fold : checked r#"assert.sameValue(typeof TypedArray.prototype.reduceRight, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.reduceRight(() => {}); try { block.resize(W * 3); } catch (_) {} view.reduceRight(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.reduceRight(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some true := by kernel_rfl

theorem expect_fold_wrong : checked r#"assert.sameValue(typeof TypedArray.prototype.reduceRight, "function"); assert.sameValue(typeof ArrayBuffer.prototype.resize, "function"); testWithBigIntTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 0); try { block.resize(W * 5); } catch (_) {} view.reduceRight(() => {}); try { block.resize(W * 3); } catch (_) {} view.reduceRight(() => {}); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.reduceRight(() => {}); throw new Test262Error("returned"); }); }, null, ["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayResize.Controls

#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_success
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_success_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_failure
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_failure_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_normal
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_normal_wrong
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_fold
#print axioms JsProof.Test262.TypedArrayResize.Controls.expect_fold_wrong

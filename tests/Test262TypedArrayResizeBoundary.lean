import Test262TypedArrayResize
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayResize.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem missing_fallback : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys();  }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem newline_throw : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw\nnew Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem bad_callback : accepted "assert.sameValue(typeof TypedArray.prototype.map, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.map(() => ++visits); try { block.resize(W * 3); } catch (_) {} view.map(() => ++visits); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.map(() => ++visits); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem shadow_width : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var C = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: C * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem shadow_view : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var block = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} block.keys(); try { block.resize(W * 3); } catch (_) {} block.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { block.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem shadow_expected : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var Test262Error; try { block.resize(W * 3 - 1); Test262Error = TypeError; } catch (_) { Test262Error = Test262Error; } assert.throws(Test262Error, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem catch_expected : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (wanted) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem catch_clobber : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) { throw 0; } view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem unsupported_operator : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W ** 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem not_the_receiver : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} block.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem missing_try : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); block.resize(W * 5); view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem wrong_helper : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"arraybuffer\"]);" = false := by kernel_rfl

theorem unknown_typeof : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof SharedArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem split_arrow : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C = > { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem body_break : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C /*\r\n*/ => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem extra : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]); assert(false);" = false := by kernel_rfl

theorem never_constructed : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 4, {maxByteLength: W * 5}); var view = C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

theorem large_setup : accepted "assert.sameValue(typeof TypedArray.prototype.keys, \"function\"); assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); testWithTypedArrayConstructors(C => { var W = C.BYTES_PER_ELEMENT; var block = new ArrayBuffer(W * 100000, {maxByteLength: W * 5}); var view = new C(block, W, 2); try { block.resize(W * 5); } catch (_) {} view.keys(); try { block.resize(W * 3); } catch (_) {} view.keys(); var wanted; try { block.resize(W * 3 - 1); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, () => { view.keys(); throw new Test262Error(\"returned\"); }); }, null, [\"passthrough\"]);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayResize.Boundary

#print axioms JsProof.Test262.TypedArrayResize.Boundary.missing_fallback
#print axioms JsProof.Test262.TypedArrayResize.Boundary.newline_throw
#print axioms JsProof.Test262.TypedArrayResize.Boundary.bad_callback
#print axioms JsProof.Test262.TypedArrayResize.Boundary.shadow_width
#print axioms JsProof.Test262.TypedArrayResize.Boundary.shadow_view
#print axioms JsProof.Test262.TypedArrayResize.Boundary.shadow_expected
#print axioms JsProof.Test262.TypedArrayResize.Boundary.catch_expected
#print axioms JsProof.Test262.TypedArrayResize.Boundary.catch_clobber
#print axioms JsProof.Test262.TypedArrayResize.Boundary.unsupported_operator
#print axioms JsProof.Test262.TypedArrayResize.Boundary.not_the_receiver
#print axioms JsProof.Test262.TypedArrayResize.Boundary.missing_try
#print axioms JsProof.Test262.TypedArrayResize.Boundary.wrong_helper
#print axioms JsProof.Test262.TypedArrayResize.Boundary.unknown_typeof
#print axioms JsProof.Test262.TypedArrayResize.Boundary.split_arrow
#print axioms JsProof.Test262.TypedArrayResize.Boundary.body_break
#print axioms JsProof.Test262.TypedArrayResize.Boundary.extra
#print axioms JsProof.Test262.TypedArrayResize.Boundary.never_constructed
#print axioms JsProof.Test262.TypedArrayResize.Boundary.large_setup

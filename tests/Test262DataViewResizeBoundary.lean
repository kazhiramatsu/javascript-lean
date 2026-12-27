import Test262DataViewResize
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewResize.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_buffer : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var block = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(block.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(block.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { block.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem shadow_view : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var view; try { block.resize(4); view = TypeError; } catch (_) { view = Test262Error; } assert.throws(view, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem shadow_builtin : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var DataView = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(DataView.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(DataView.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { DataView.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem wrong_buffer : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(other, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem catch_scope : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (wanted) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem throw_line : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw/*\n*/new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem extra_statement : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); }); view.getUint16(0);" = false := by kernel_rfl

theorem wrong_key : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getSomething(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem mixed_receiver : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(block.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem wrong_handler : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) { throw 1; } assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem call_extra : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0, false, false), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem shadow_undefined : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var undefined = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(undefined.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(undefined.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { undefined.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem range_guard : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 4097}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem without_throw : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0);  });" = false := by kernel_rfl

theorem unsupported_host : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { $262.detachArrayBuffer(block); } catch (_) {} assert.sameValue(view.getUint16(0), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

theorem split_bigint : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize, \"function\"); var block = new ArrayBuffer(8, {maxByteLength: 16}); var view = new DataView(block, 1, 4); try { block.resize(16); } catch (_) {} assert.sameValue(view.setBigInt64(0,1 n), 0); try { block.resize(5); } catch (_) {} assert.sameValue(view.getUint16(0), 0); var wanted; try { block.resize(4); wanted = TypeError; } catch (_) { wanted = Test262Error; } assert.throws(wanted, function() { view.getUint16(0); throw new Test262Error(\"normal\"); });" = false := by kernel_rfl

end JsProof.Test262.DataViewResize.Boundary

#print axioms JsProof.Test262.DataViewResize.Boundary.shadow_buffer
#print axioms JsProof.Test262.DataViewResize.Boundary.shadow_view
#print axioms JsProof.Test262.DataViewResize.Boundary.shadow_builtin
#print axioms JsProof.Test262.DataViewResize.Boundary.wrong_buffer
#print axioms JsProof.Test262.DataViewResize.Boundary.catch_scope
#print axioms JsProof.Test262.DataViewResize.Boundary.throw_line
#print axioms JsProof.Test262.DataViewResize.Boundary.extra_statement
#print axioms JsProof.Test262.DataViewResize.Boundary.wrong_key
#print axioms JsProof.Test262.DataViewResize.Boundary.mixed_receiver
#print axioms JsProof.Test262.DataViewResize.Boundary.wrong_handler
#print axioms JsProof.Test262.DataViewResize.Boundary.call_extra
#print axioms JsProof.Test262.DataViewResize.Boundary.shadow_undefined
#print axioms JsProof.Test262.DataViewResize.Boundary.range_guard
#print axioms JsProof.Test262.DataViewResize.Boundary.without_throw
#print axioms JsProof.Test262.DataViewResize.Boundary.unsupported_host
#print axioms JsProof.Test262.DataViewResize.Boundary.split_bigint

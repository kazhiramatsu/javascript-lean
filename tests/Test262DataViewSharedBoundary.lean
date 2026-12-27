import Test262DataViewShared
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewShared.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem unshared : accepted "var buf = new ArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem second_family : accepted "var buf = new SharedArrayBuffer(8); var b2=new ArrayBuffer(3); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem worker : accepted "var buf = new SharedArrayBuffer(8); postMessage(buf); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem growable : accepted "var buf = new SharedArrayBuffer(8,{maxByteLength:16}); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem typed : accepted "var buf = new SharedArrayBuffer(8); var view = new Uint8Array(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem unshared_inner : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(new ArrayBuffer(3)); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem atomics : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(Atomics.load(view,1), 0);" = false := by kernel_rfl

theorem shadow : accepted "var SharedArrayBuffer = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem no_test : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); view.getInt32(1);" = false := by kernel_rfl

theorem accessor_only : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.byteLength, 0);" = false := by kernel_rfl

theorem unknown_method : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getUint1(1), 0);" = false := by kernel_rfl

theorem new_target : accepted "var buf = new SharedArrayBuffer(8); var view = Reflect.construct(DataView,[buf]); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem not_literal : accepted "var buf = new SharedArrayBuffer(2*4); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem detach : accepted "var buf = new SharedArrayBuffer(8); $DETACHBUFFER(buf); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0);" = false := by kernel_rfl

theorem old_arrow : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.throws(RangeError, () ? view.getInt32(6));" = false := by kernel_rfl

theorem suffix : accepted "var buf = new SharedArrayBuffer(8); var view = new DataView(buf); assert.sameValue(view.getInt32(1), 0); throw 1;" = false := by kernel_rfl

end JsProof.Test262.DataViewShared.Boundary

#print axioms JsProof.Test262.DataViewShared.Boundary.unshared
#print axioms JsProof.Test262.DataViewShared.Boundary.second_family
#print axioms JsProof.Test262.DataViewShared.Boundary.worker
#print axioms JsProof.Test262.DataViewShared.Boundary.growable
#print axioms JsProof.Test262.DataViewShared.Boundary.typed
#print axioms JsProof.Test262.DataViewShared.Boundary.unshared_inner
#print axioms JsProof.Test262.DataViewShared.Boundary.atomics
#print axioms JsProof.Test262.DataViewShared.Boundary.shadow
#print axioms JsProof.Test262.DataViewShared.Boundary.no_test
#print axioms JsProof.Test262.DataViewShared.Boundary.accessor_only
#print axioms JsProof.Test262.DataViewShared.Boundary.unknown_method
#print axioms JsProof.Test262.DataViewShared.Boundary.new_target
#print axioms JsProof.Test262.DataViewShared.Boundary.not_literal
#print axioms JsProof.Test262.DataViewShared.Boundary.detach
#print axioms JsProof.Test262.DataViewShared.Boundary.old_arrow
#print axioms JsProof.Test262.DataViewShared.Boundary.suffix

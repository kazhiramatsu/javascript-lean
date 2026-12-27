import Test262DataViewDetachEdition
import Test262Reflexivity

/-! Additional detachment diagnostics and explicit nonmatches. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewDetachEdition.Boundary

private def report (source : String) : Option Finding := do
  let .ok ts := lexAll source | none
  diagnose (← parse ts)

theorem offset : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0);"# = some ⟨.byteOffset,6,3,2⟩ := by kernel_rfl

theorem length : report r#"let a = new ArrayBuffer(6); let view = new DataView(a,2); $DETACHBUFFER(a); assert.sameValue(view.byteLength,0);"# = some ⟨.byteLength,6,2,4⟩ := by kernel_rfl

theorem empty : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,6); $DETACHBUFFER(a); assert.sameValue(view.byteLength,0);"# = some ⟨.byteLength,6,6,0⟩ := by kernel_rfl

theorem no_detach : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem unrelated : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(other); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem wrong_observed : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(other.byteOffset,0);"# = none := by kernel_rfl

theorem shared : report r#"var a = new SharedArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem no_view : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,5,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem invalid_name : report r#"var assert = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem alias : report r#"var a = new ArrayBuffer(6); var a = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem observer_buffer : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.buffer,0);"# = none := by kernel_rfl

theorem expected_nonzero : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,1);"# = none := by kernel_rfl

theorem negative_zero : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,-0);"# = none := by kernel_rfl

theorem extra_call : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); other(); assert.sameValue(view.byteOffset,0);"# = none := by kernel_rfl

theorem trailing : report r#"var a = new ArrayBuffer(6); var view = new DataView(a,3,2); $DETACHBUFFER(a); assert.sameValue(view.byteOffset,0); after();"# = none := by kernel_rfl

end JsProof.Test262.DataViewDetachEdition.Boundary

#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.offset
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.length
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.empty
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.no_detach
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.unrelated
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.wrong_observed
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.shared
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.no_view
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.invalid_name
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.alias
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.observer_buffer
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.expected_nonzero
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.negative_zero
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.extra_call
#print axioms JsProof.Test262.DataViewDetachEdition.Boundary.trailing

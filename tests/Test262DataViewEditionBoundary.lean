import Test262DataViewEdition
import Test262Reflexivity

/-! Diagnostic controls. All preceding assertions must succeed. An
unexpected numeric result on a valid view is a different condition. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewEdition.Boundary

private def report (source : String) : Option Finding := do
  let .ok ts := lexAll source | none
  diagnose (← parse ts)

theorem fixed : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(2); } catch (_) {} assert.sameValue(v.byteLength,0);"# = some ⟨.byteLength,2,1,some 2⟩ := by kernel_rfl

theorem tracking : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1); assert.sameValue(v.byteLength,3); try { b.resize(0); } catch (_) {} assert.sameValue(v.byteOffset,0);"# = some ⟨.byteOffset,0,1,none⟩ := by kernel_rfl

theorem wrong_previous : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,1); try { b.resize(2); } catch (_) {} assert.sameValue(v.byteLength,0);"# = none := by kernel_rfl

theorem expected_nonzero : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(2); } catch (_) {} assert.sameValue(v.byteLength,1);"# = none := by kernel_rfl

theorem wrong_type : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"number"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(2); } catch (_) {} assert.sameValue(v.byteLength,0);"# = none := by kernel_rfl

theorem failed_resize : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(6); } catch (_) {} assert.sameValue(v.byteLength,0);"# = none := by kernel_rfl

theorem still_valid : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(3); } catch (_) {} assert.sameValue(v.byteLength,0);"# = none := by kernel_rfl

theorem trailing_code : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var v = new DataView(b,1,2); assert.sameValue(v.byteLength,2); try { b.resize(2); } catch (_) {} assert.sameValue(v.byteLength,0); throw 1;"# = none := by kernel_rfl

theorem shadow : report r#"assert.sameValue(typeof ArrayBuffer.prototype.resize,"function"); var b = new ArrayBuffer(4,{maxByteLength: 5}); var b = new DataView(b,1,2); assert.sameValue(b.byteLength,2); try { b.resize(2); } catch (_) {} assert.sameValue(b.byteLength,0);"# = none := by kernel_rfl

#print axioms JsProof.Test262.DataViewEdition.Boundary.fixed
#print axioms JsProof.Test262.DataViewEdition.Boundary.tracking
#print axioms JsProof.Test262.DataViewEdition.Boundary.wrong_previous
#print axioms JsProof.Test262.DataViewEdition.Boundary.expected_nonzero
#print axioms JsProof.Test262.DataViewEdition.Boundary.wrong_type
#print axioms JsProof.Test262.DataViewEdition.Boundary.failed_resize
#print axioms JsProof.Test262.DataViewEdition.Boundary.still_valid
#print axioms JsProof.Test262.DataViewEdition.Boundary.trailing_code
#print axioms JsProof.Test262.DataViewEdition.Boundary.shadow

end JsProof.Test262.DataViewEdition.Boundary

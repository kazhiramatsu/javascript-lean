import Test262DataViewAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem invoke_prototype : checked r#"assert.throws(TypeError, function() { DataView.prototype.buffer; });"# = some true := by kernel_rfl

theorem invoke_prototype_wrong : checked r#"assert.throws(RangeError, function() { DataView.prototype.buffer; });"# = some false := by kernel_rfl

theorem invoke_bare : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset").get; assert.throws(TypeError, function() { peek(); });"# = some true := by kernel_rfl

theorem invoke_bare_wrong : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset").get; assert.throws(RangeError, function() { peek(); });"# = some false := by kernel_rfl

theorem invoke_descriptor : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"buffer").get; assert.throws(TypeError, function() { peek(); });"# = some true := by kernel_rfl

theorem invoke_descriptor_wrong : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"buffer").get; assert.throws(RangeError, function() { peek(); });"# = some false := by kernel_rfl

theorem invoke_shared : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"byteLength").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });"# = some true := by kernel_rfl

theorem invoke_shared_wrong : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"byteLength").get; var backing = new SharedArrayBuffer(16); assert.throws(RangeError, function() { peek.call(backing); });"# = some false := by kernel_rfl

theorem invoke_method : checked r#"var probe = DataView.prototype.setInt32; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { probe.call(backing); });"# = some true := by kernel_rfl

theorem invoke_method_wrong : checked r#"var probe = DataView.prototype.setInt32; var backing = new SharedArrayBuffer(16); assert.throws(RangeError, function() { probe.call(backing); });"# = some false := by kernel_rfl

theorem invoke_prior : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"buffer").get; assert.throws(TypeError, function() { peek.call([]); });var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });"# = some true := by kernel_rfl

theorem invoke_prior_wrong : checked r#"var peek = Object.getOwnPropertyDescriptor(DataView.prototype,"buffer").get; assert.throws(RangeError, function() { peek.call([]); });var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewAccess.Controls

#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_prototype
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_prototype_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_bare
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_bare_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_descriptor
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_descriptor_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_shared
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_shared_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_method
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_method_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_prior
#print axioms JsProof.Test262.DataViewAccess.Controls.invoke_prior_wrong

import Test262DataViewDirect
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewDirect.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem identity_shared_buffer : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);"# = some true := by kernel_rfl

theorem identity_shared_buffer_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, read);assert.sameValue(read.constructor, DataView);"# = some false := by kernel_rfl

theorem identity_rebind : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var prev=buf; buf=new ArrayBuffer(0); assert.sameValue(read.buffer, prev);assert.sameValue(Object.getPrototypeOf(read), DataView.prototype);"# = some true := by kernel_rfl

theorem identity_rebind_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var prev=buf; buf=new ArrayBuffer(0); assert.sameValue(read.buffer, buf);assert.sameValue(Object.getPrototypeOf(read), DataView.prototype);"# = some false := by kernel_rfl

theorem identity_reassign : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var first=read; read=new DataView(buf,2); assert.sameValue(first.constructor, DataView);assert.sameValue(first.byteOffset, 1);assert.sameValue(read.byteOffset, 2);"# = some true := by kernel_rfl

theorem identity_reassign_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var first=read; read=new DataView(buf,2); assert.sameValue(first.constructor, DataView);assert.sameValue(first.byteOffset, 2);assert.sameValue(read.byteOffset, 2);"# = some false := by kernel_rfl

theorem identity_parent : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); assert.sameValue(Object.getPrototypeOf(read), DataView.prototype);"# = some true := by kernel_rfl

theorem identity_parent_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); assert.sameValue(Object.getPrototypeOf(read), Function.prototype);"# = some false := by kernel_rfl

theorem identity_ctor : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); assert.sameValue(read.constructor, DataView);"# = some true := by kernel_rfl

theorem identity_ctor_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); assert.sameValue(read.constructor, read);"# = some false := by kernel_rfl

theorem identity_intrinsic : checked r#"assert.sameValue(typeof DataView, "function");assert.sameValue(Object.isExtensible(DataView), true);assert.sameValue(Object.getPrototypeOf(DataView), Function.prototype);"# = some true := by kernel_rfl

theorem identity_intrinsic_wrong : checked r#"assert.sameValue(typeof DataView, "function");assert.sameValue(Object.isExtensible(DataView), true);assert.sameValue(Object.getPrototypeOf(DataView), DataView.prototype);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Controls

#print axioms JsProof.Test262.DataViewDirect.Controls.identity_shared_buffer
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_shared_buffer_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_rebind
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_rebind_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_reassign
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_reassign_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_parent
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_parent_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_ctor
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_ctor_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_intrinsic
#print axioms JsProof.Test262.DataViewDirect.Controls.identity_intrinsic_wrong

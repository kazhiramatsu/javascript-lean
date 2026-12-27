import Test262DataViewRange
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewRange.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem view_identity : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.buffer,b);"# = some true := by kernel_rfl

theorem view_shift : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteOffset,3);"# = some true := by kernel_rfl

theorem view_size : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteLength,8);"# = some true := by kernel_rfl

theorem view_rebind : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);d=new DataView(b,16);assert.sameValue(d.byteLength,0);assert.throws(RangeError,function(){d.getInt8(0);});"# = some true := by kernel_rfl

theorem view_local : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var old=d;d=new DataView(b,1,2);assert.sameValue(old.byteLength,8);assert.sameValue(d.byteOffset,1);"# = some true := by kernel_rfl

theorem view_none : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);let x=new DataView(new ArrayBuffer(3));assert.sameValue(x.byteLength,3);"# = some true := by kernel_rfl

theorem view_distinct : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var c=new ArrayBuffer(16);assert.sameValue(d.buffer,c);"# = some false := by kernel_rfl

theorem view_wrong_count : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteLength,13);"# = some false := by kernel_rfl

theorem view_same : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteOffset,0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewRange.Controls

#print axioms JsProof.Test262.DataViewRange.Controls.view_identity
#print axioms JsProof.Test262.DataViewRange.Controls.view_shift
#print axioms JsProof.Test262.DataViewRange.Controls.view_size
#print axioms JsProof.Test262.DataViewRange.Controls.view_rebind
#print axioms JsProof.Test262.DataViewRange.Controls.view_local
#print axioms JsProof.Test262.DataViewRange.Controls.view_none
#print axioms JsProof.Test262.DataViewRange.Controls.view_distinct
#print axioms JsProof.Test262.DataViewRange.Controls.view_wrong_count
#print axioms JsProof.Test262.DataViewRange.Controls.view_same

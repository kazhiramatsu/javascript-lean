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

theorem length_undefined : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,2,undefined); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 3);"# = some true := by kernel_rfl

theorem length_undefined_wrong : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,2,undefined); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 0);"# = some false := by kernel_rfl

theorem length_returned_undefined : checked r#"var buf = new ArrayBuffer(5); var n = {valueOf(){return undefined;}}; var x = new DataView(buf,2,n); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 0);"# = some true := by kernel_rfl

theorem length_returned_undefined_wrong : checked r#"var buf = new ArrayBuffer(5); var n = {valueOf(){return undefined;}}; var x = new DataView(buf,2,n); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 3);"# = some false := by kernel_rfl

theorem length_implicit : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf,1); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 4);"# = some true := by kernel_rfl

theorem length_implicit_wrong : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf,1); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 5);"# = some false := by kernel_rfl

theorem length_empty : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf,5,0); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 0);"# = some true := by kernel_rfl

theorem length_empty_wrong : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf,5,0); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, -0);"# = some false := by kernel_rfl

theorem length_null : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,1,null); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 0);"# = some true := by kernel_rfl

theorem length_null_wrong : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,1,null); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 4);"# = some false := by kernel_rfl

theorem length_default : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 5);"# = some true := by kernel_rfl

theorem length_default_wrong : checked r#"var buf = new SharedArrayBuffer(5); var x = new DataView(buf); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Controls

#print axioms JsProof.Test262.DataViewDirect.Controls.length_undefined
#print axioms JsProof.Test262.DataViewDirect.Controls.length_undefined_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.length_returned_undefined
#print axioms JsProof.Test262.DataViewDirect.Controls.length_returned_undefined_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.length_implicit
#print axioms JsProof.Test262.DataViewDirect.Controls.length_implicit_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.length_empty
#print axioms JsProof.Test262.DataViewDirect.Controls.length_empty_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.length_null
#print axioms JsProof.Test262.DataViewDirect.Controls.length_null_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.length_default
#print axioms JsProof.Test262.DataViewDirect.Controls.length_default_wrong

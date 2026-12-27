import Test262DataViewHelpers
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewHelpers.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem query_zero : checked r#"assert.sameValue(isConstructor(DataView), true); new DataView(new ArrayBuffer(0));"# = some true := by kernel_rfl

theorem query_zero_wrong : checked r#"assert.sameValue(isConstructor(DataView), false); new DataView(new ArrayBuffer(0));"# = some false := by kernel_rfl

theorem query_end : checked r#"assert.sameValue(isConstructor(DataView), true); new DataView(new ArrayBuffer(4),4);"# = some true := by kernel_rfl

theorem query_end_wrong : checked r#"assert.sameValue(isConstructor(DataView), false); new DataView(new ArrayBuffer(4),4);"# = some false := by kernel_rfl

theorem query_empty : checked r#"assert.sameValue(isConstructor(DataView), true); new DataView(new ArrayBuffer());"# = some true := by kernel_rfl

theorem query_empty_wrong : checked r#"assert.sameValue(isConstructor(DataView), false); new DataView(new ArrayBuffer());"# = some false := by kernel_rfl

theorem query_shared : checked r#"assert.sameValue(isConstructor(DataView), true); new DataView(new SharedArrayBuffer(1),0);"# = some true := by kernel_rfl

theorem query_shared_wrong : checked r#"assert.sameValue(isConstructor(DataView), false); new DataView(new SharedArrayBuffer(1),0);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewHelpers.Controls

#print axioms JsProof.Test262.DataViewHelpers.Controls.query_zero
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_zero_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_end
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_end_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_empty
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_empty_wrong
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_shared
#print axioms JsProof.Test262.DataViewHelpers.Controls.query_shared_wrong

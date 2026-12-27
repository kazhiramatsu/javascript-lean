import Test262DataViewPrimitive
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewPrimitive.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fallback_missing : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({}), 1n);"# = some true := by kernel_rfl

theorem fallback_missing_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({}), 2n);"# = some false := by kernel_rfl

theorem fallback_inert : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:{},toString:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem fallback_inert_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:{},toString:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

theorem fallback_wrapped : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return Object(1); },toString:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem fallback_wrapped_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return Object(1); },toString:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

theorem fallback_result : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return {}; },toString:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem fallback_result_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return {}; },toString:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewPrimitive.Controls

#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_missing
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_missing_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_inert
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_inert_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_wrapped
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_wrapped_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_result
#print axioms JsProof.Test262.DataViewPrimitive.Controls.fallback_result_wrong

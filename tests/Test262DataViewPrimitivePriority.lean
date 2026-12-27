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

theorem priority_symbol : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({[Symbol.toPrimitive]:function(){ return 1; },valueOf:poison,toString:poison}), 258n);"# = some true := by kernel_rfl

theorem priority_symbol_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({[Symbol.toPrimitive]:function(){ return 1; },valueOf:poison,toString:poison}), 259n);"# = some false := by kernel_rfl

theorem priority_valueof : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; },toString:poison}), 258n);"# = some true := by kernel_rfl

theorem priority_valueof_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; },toString:poison}), 259n);"# = some false := by kernel_rfl

theorem priority_toString : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({toString:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem priority_toString_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({toString:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

theorem priority_absent : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({[Symbol.toPrimitive]:undefined,valueOf:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem priority_absent_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({[Symbol.toPrimitive]:undefined,valueOf:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

theorem priority_null : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigInt64({valueOf:function(){ return 1; },[Symbol.toPrimitive]:null}), 258n);"# = some true := by kernel_rfl

theorem priority_null_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigInt64({valueOf:function(){ return 1; },[Symbol.toPrimitive]:null}), 259n);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewPrimitive.Controls

#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_symbol
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_symbol_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_valueof
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_valueof_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_toString
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_toString_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_absent
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_absent_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_null
#print axioms JsProof.Test262.DataViewPrimitive.Controls.priority_null_wrong

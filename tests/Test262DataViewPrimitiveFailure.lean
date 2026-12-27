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

theorem failure_object : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return {}; },valueOf:function(){ return 1; }}); });"# = some true := by kernel_rfl

theorem failure_object_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(RangeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return {}; },valueOf:function(){ return 1; }}); });"# = some false := by kernel_rfl

theorem failure_wrapped : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return Object(1); },valueOf:function(){ return 1; }}); });"# = some true := by kernel_rfl

theorem failure_wrapped_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(RangeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return Object(1); },valueOf:function(){ return 1; }}); });"# = some false := by kernel_rfl

theorem failure_inert : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:{},valueOf:function(){ return 1; }}); });"# = some true := by kernel_rfl

theorem failure_inert_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(RangeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:{},valueOf:function(){ return 1; }}); });"# = some false := by kernel_rfl

theorem failure_both : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({valueOf:null,toString:function(){ return {}; }}); });"# = some true := by kernel_rfl

theorem failure_both_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(RangeError, function(){ view.getBigUint64({valueOf:null,toString:function(){ return {}; }}); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewPrimitive.Controls

#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_object
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_object_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_wrapped
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_wrapped_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_inert
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_inert_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_both
#print axioms JsProof.Test262.DataViewPrimitive.Controls.failure_both_wrong

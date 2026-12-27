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

theorem throwing_symbol : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new BadIndex(); },valueOf:function(){ return 1; }}); });"# = some true := by kernel_rfl

theorem throwing_symbol_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(Test262Error, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new BadIndex(); },valueOf:function(){ return 1; }}); });"# = some false := by kernel_rfl

theorem throwing_fallback : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({valueOf:function(){ return {}; },toString:function(){ throw new BadIndex(); }}); });"# = some true := by kernel_rfl

theorem throwing_fallback_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({valueOf:function(){ return {}; },toString:function(){ throw new BadIndex(); }}); });"# = some false := by kernel_rfl

theorem throwing_alias : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(Test262Error, function(){ view.getBigUint64({valueOf:poison,toString:function(){ return 1; }}); });"# = some true := by kernel_rfl

theorem throwing_alias_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({valueOf:poison,toString:function(){ return 1; }}); });"# = some false := by kernel_rfl

theorem throwing_bounds : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(RangeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return 3; }}); });"# = some true := by kernel_rfl

theorem throwing_bounds_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(TypeError, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ return 3; }}); });"# = some false := by kernel_rfl

theorem throwing_continues : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new BadIndex(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);"# = some true := by kernel_rfl

theorem throwing_continues_wrong : checked r#"var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new BadIndex(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 259n);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewPrimitive.Controls

#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_symbol
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_symbol_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_fallback
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_fallback_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_alias
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_alias_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_bounds
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_bounds_wrong
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_continues
#print axioms JsProof.Test262.DataViewPrimitive.Controls.throwing_continues_wrong

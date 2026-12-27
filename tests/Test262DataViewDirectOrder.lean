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

theorem order_at_end : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,5,poison); });"# = some true := by kernel_rfl

theorem order_at_end_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(RangeError, function() { new DataView(buf,5,poison); });"# = some false := by kernel_rfl

theorem order_over_end : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(RangeError, function() { new DataView(buf,6,poison); });"# = some true := by kernel_rfl

theorem order_over_end_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,6,poison); });"# = some false := by kernel_rfl

theorem order_first_throw : checked r#"var buf = new SharedArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison,Symbol()); });"# = some true := by kernel_rfl

theorem order_first_throw_wrong : checked r#"var buf = new SharedArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(buf,poison,Symbol()); });"# = some false := by kernel_rfl

theorem order_symbol : checked r#"var buf = new SharedArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(buf,Symbol(),poison); });"# = some true := by kernel_rfl

theorem order_symbol_wrong : checked r#"var buf = new SharedArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,Symbol(),poison); });"# = some false := by kernel_rfl

theorem order_to_string : checked r#"var buf = new ArrayBuffer(5); var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,1,poison); });"# = some true := by kernel_rfl

theorem order_to_string_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(buf,1,poison); });"# = some false := by kernel_rfl

theorem order_repeat : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });assert.throws(Test262Error, function() { new DataView(buf,2,poison); });"# = some true := by kernel_rfl

theorem order_repeat_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });assert.throws(Test262Error, function() { new DataView(buf,9,poison); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Controls

#print axioms JsProof.Test262.DataViewDirect.Controls.order_at_end
#print axioms JsProof.Test262.DataViewDirect.Controls.order_at_end_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.order_over_end
#print axioms JsProof.Test262.DataViewDirect.Controls.order_over_end_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.order_first_throw
#print axioms JsProof.Test262.DataViewDirect.Controls.order_first_throw_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.order_symbol
#print axioms JsProof.Test262.DataViewDirect.Controls.order_symbol_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.order_to_string
#print axioms JsProof.Test262.DataViewDirect.Controls.order_to_string_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.order_repeat
#print axioms JsProof.Test262.DataViewDirect.Controls.order_repeat_wrong

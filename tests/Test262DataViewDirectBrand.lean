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

theorem brand_without_new : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { DataView(buf,poison); });"# = some true := by kernel_rfl

theorem brand_without_new_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { DataView(buf,poison); });"# = some false := by kernel_rfl

theorem brand_plain : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView({},poison); });"# = some true := by kernel_rfl

theorem brand_plain_wrong : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView({},poison); });"# = some false := by kernel_rfl

theorem brand_typed : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; var tmp = new Int8Array(); assert.throws(TypeError, function() { new DataView(tmp,poison); });"# = some true := by kernel_rfl

theorem brand_typed_wrong : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; var tmp = new Int8Array(); assert.throws(Test262Error, function() { new DataView(tmp,poison); });"# = some false := by kernel_rfl

theorem brand_view : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(read,poison); });"# = some true := by kernel_rfl

theorem brand_view_wrong : checked r#"var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(read,poison); });"# = some false := by kernel_rfl

theorem brand_symbol : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(Symbol("x"),poison); });"# = some true := by kernel_rfl

theorem brand_symbol_wrong : checked r#"var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(Symbol("x"),poison); });"# = some false := by kernel_rfl

theorem brand_proper : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });"# = some true := by kernel_rfl

theorem brand_proper_wrong : checked r#"var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function() { new DataView(buf,poison); });"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Controls

#print axioms JsProof.Test262.DataViewDirect.Controls.brand_without_new
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_without_new_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_plain
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_plain_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_typed
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_typed_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_view
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_view_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_symbol
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_symbol_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_proper
#print axioms JsProof.Test262.DataViewDirect.Controls.brand_proper_wrong

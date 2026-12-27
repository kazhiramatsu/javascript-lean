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

theorem index_fraction : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,1.99,2.9); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 2);"# = some true := by kernel_rfl

theorem index_fraction_wrong : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,1.99,2.9); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 3);"# = some false := by kernel_rfl

theorem index_near_zero : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,-0.99); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 5);"# = some true := by kernel_rfl

theorem index_near_zero_wrong : checked r#"var buf = new ArrayBuffer(5); var x = new DataView(buf,-0.99); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 4);"# = some false := by kernel_rfl

theorem index_symbol : checked r#"var buf = new ArrayBuffer(5); var s = Symbol("idx"); assert.throws(TypeError, function() { new DataView(buf,0,s); });"# = some true := by kernel_rfl

theorem index_symbol_wrong : checked r#"var buf = new ArrayBuffer(5); var s = Symbol("idx"); assert.throws(RangeError, function() { new DataView(buf,0,s); });"# = some false := by kernel_rfl

theorem index_bigint : checked r#"var buf = new ArrayBuffer(5); assert.throws(TypeError, function() { new DataView(buf,1n); });"# = some true := by kernel_rfl

theorem index_bigint_wrong : checked r#"var buf = new ArrayBuffer(5); assert.throws(RangeError, function() { new DataView(buf,1n); });"# = some false := by kernel_rfl

theorem index_infinite : checked r#"var buf = new ArrayBuffer(5); assert.throws(RangeError, function() { new DataView(buf,0,Infinity); });"# = some true := by kernel_rfl

theorem index_infinite_wrong : checked r#"var buf = new ArrayBuffer(5); assert.throws(TypeError, function() { new DataView(buf,0,Infinity); });"# = some false := by kernel_rfl

theorem index_string : checked r#"var buf = new ArrayBuffer(5); var n = {toString: function(){return "3";}}; var x = new DataView(buf,true,n); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 3);"# = some true := by kernel_rfl

theorem index_string_wrong : checked r#"var buf = new ArrayBuffer(5); var n = {toString: function(){return "3";}}; var x = new DataView(buf,true,n); assert.sameValue(x.constructor, DataView);assert.sameValue(x.byteLength, 4);"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Controls

#print axioms JsProof.Test262.DataViewDirect.Controls.index_fraction
#print axioms JsProof.Test262.DataViewDirect.Controls.index_fraction_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.index_near_zero
#print axioms JsProof.Test262.DataViewDirect.Controls.index_near_zero_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.index_symbol
#print axioms JsProof.Test262.DataViewDirect.Controls.index_symbol_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.index_bigint
#print axioms JsProof.Test262.DataViewDirect.Controls.index_bigint_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.index_infinite
#print axioms JsProof.Test262.DataViewDirect.Controls.index_infinite_wrong
#print axioms JsProof.Test262.DataViewDirect.Controls.index_string
#print axioms JsProof.Test262.DataViewDirect.Controls.index_string_wrong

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

theorem index_limit : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getUint8(9007199254740992);});"# = some true := by kernel_rfl

theorem index_negative : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getUint8(-1.5);});"# = some true := by kernel_rfl

theorem index_infinite : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.setFloat16(Infinity,1);});"# = some true := by kernel_rfl

theorem index_below : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getInt32(-Infinity);});"# = some true := by kernel_rfl

theorem index_fraction : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt8(-0.9),0);"# = some true := by kernel_rfl

theorem index_truncate : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getUint8(7.99),0);"# = some true := by kernel_rfl

theorem index_nan : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getFloat16(NaN),0);"# = some true := by kernel_rfl

theorem index_negative_zero : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt8(-0),0);"# = some true := by kernel_rfl

theorem index_text : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt16('6'),0);"# = some true := by kernel_rfl

theorem index_big : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()=>d.getInt16(0n));"# = some true := by kernel_rfl

theorem index_default : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt32(),0);"# = some true := by kernel_rfl

theorem index_none : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getFloat64(0);});"# = some false := by kernel_rfl

theorem index_fraction_fail : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getUint8(-0.9);});"# = some false := by kernel_rfl

theorem index_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()=>d.getUint16(7));"# = some false := by kernel_rfl

end JsProof.Test262.DataViewRange.Controls

#print axioms JsProof.Test262.DataViewRange.Controls.index_limit
#print axioms JsProof.Test262.DataViewRange.Controls.index_negative
#print axioms JsProof.Test262.DataViewRange.Controls.index_infinite
#print axioms JsProof.Test262.DataViewRange.Controls.index_below
#print axioms JsProof.Test262.DataViewRange.Controls.index_fraction
#print axioms JsProof.Test262.DataViewRange.Controls.index_truncate
#print axioms JsProof.Test262.DataViewRange.Controls.index_nan
#print axioms JsProof.Test262.DataViewRange.Controls.index_negative_zero
#print axioms JsProof.Test262.DataViewRange.Controls.index_text
#print axioms JsProof.Test262.DataViewRange.Controls.index_big
#print axioms JsProof.Test262.DataViewRange.Controls.index_default
#print axioms JsProof.Test262.DataViewRange.Controls.index_none
#print axioms JsProof.Test262.DataViewRange.Controls.index_fraction_fail
#print axioms JsProof.Test262.DataViewRange.Controls.index_wrong

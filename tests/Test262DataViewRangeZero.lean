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

theorem zero_alias : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var a=new Uint8Array(b,3);assert.throws(RangeError,function(){d.setBigInt64(1,42n);});assert.sameValue(a[7],0);"# = some true := by kernel_rfl

theorem zero_shared : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var t=new DataView(b,0);assert.throws(RangeError,function(){d.setInt32(6,3);});assert.sameValue(t.getInt8(10),0);"# = some true := by kernel_rfl

theorem zero_float : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getFloat64(0,true),0);assert.sameValue(d.getFloat16(6,false),0);"# = some true := by kernel_rfl

theorem zero_byte : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt8(7),0);"# = some true := by kernel_rfl

theorem zero_bound : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getUint32(5);});"# = some true := by kernel_rfl

theorem zero_big : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getBigUint64(0),0n);"# = some true := by kernel_rfl

theorem zero_signed : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getFloat32(1),-0);"# = some false := by kernel_rfl

theorem zero_domain : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getBigInt64(0),0);"# = some false := by kernel_rfl

theorem zero_visible : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.setInt8(9,66);});assert.sameValue(d.getInt8(0),66);"# = some false := by kernel_rfl

theorem zero_overshoot : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getUint8(7);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewRange.Controls

#print axioms JsProof.Test262.DataViewRange.Controls.zero_alias
#print axioms JsProof.Test262.DataViewRange.Controls.zero_shared
#print axioms JsProof.Test262.DataViewRange.Controls.zero_float
#print axioms JsProof.Test262.DataViewRange.Controls.zero_byte
#print axioms JsProof.Test262.DataViewRange.Controls.zero_bound
#print axioms JsProof.Test262.DataViewRange.Controls.zero_big
#print axioms JsProof.Test262.DataViewRange.Controls.zero_signed
#print axioms JsProof.Test262.DataViewRange.Controls.zero_domain
#print axioms JsProof.Test262.DataViewRange.Controls.zero_visible
#print axioms JsProof.Test262.DataViewRange.Controls.zero_overshoot

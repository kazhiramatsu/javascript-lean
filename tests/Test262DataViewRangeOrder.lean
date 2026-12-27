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

theorem order_early : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(RangeError,function(){d.setInt32(-1,v);});"# = some true := by kernel_rfl

theorem order_late : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setInt32(99,v);});"# = some true := by kernel_rfl

theorem order_string : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={toString: function(){throw new Test262Error('x');}};assert.throws(Test262Error,function(){d.getBigInt64(v);});"# = some true := by kernel_rfl

theorem order_receiver : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setBigInt64(v,7);});"# = some true := by kernel_rfl

theorem order_second : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setBigInt64(0,v);});assert.throws(Test262Error,function(){d.setBigUint64(9,v);});"# = some true := by kernel_rfl

theorem order_typed : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()=>d.setBigUint64(9,42));"# = some true := by kernel_rfl

theorem order_number : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()=>d.setFloat32(99,12n));"# = some true := by kernel_rfl

theorem order_missing : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()=>d.setBigInt64(0));"# = some true := by kernel_rfl

theorem order_symbol : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var s=Symbol('x');assert.throws(TypeError,()=>d.setInt8(s));"# = some true := by kernel_rfl

theorem order_continued : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setInt8(v,9);});assert.sameValue(d.getBigInt64(0),0n);"# = some true := by kernel_rfl

theorem order_inverted : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={toString: function(){throw new Test262Error('x');}};assert.throws(RangeError,function(){d.setFloat32(99,v);});"# = some false := by kernel_rfl

theorem order_first : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){d.setInt16(Infinity,v);});"# = some false := by kernel_rfl

theorem order_big : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.setBigInt64(99,42);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewRange.Controls

#print axioms JsProof.Test262.DataViewRange.Controls.order_early
#print axioms JsProof.Test262.DataViewRange.Controls.order_late
#print axioms JsProof.Test262.DataViewRange.Controls.order_string
#print axioms JsProof.Test262.DataViewRange.Controls.order_receiver
#print axioms JsProof.Test262.DataViewRange.Controls.order_second
#print axioms JsProof.Test262.DataViewRange.Controls.order_typed
#print axioms JsProof.Test262.DataViewRange.Controls.order_number
#print axioms JsProof.Test262.DataViewRange.Controls.order_missing
#print axioms JsProof.Test262.DataViewRange.Controls.order_symbol
#print axioms JsProof.Test262.DataViewRange.Controls.order_continued
#print axioms JsProof.Test262.DataViewRange.Controls.order_inverted
#print axioms JsProof.Test262.DataViewRange.Controls.order_first
#print axioms JsProof.Test262.DataViewRange.Controls.order_big

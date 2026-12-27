import Test262DataViewDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem precedence_negative : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.getUint8(-1);});"# = some true := by kernel_rfl

theorem precedence_negative_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.getUint8(-1);});"# = some false := by kernel_rfl

theorem precedence_oversize : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.getUint8(999);});"# = some true := by kernel_rfl

theorem precedence_oversize_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.getUint8(999);});"# = some false := by kernel_rfl

theorem precedence_little : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.getFloat64(8,true);});"# = some true := by kernel_rfl

theorem precedence_little_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.getFloat64(8,true);});"# = some false := by kernel_rfl

theorem precedence_big : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.setBigUint64(10,1n,true);});"# = some true := by kernel_rfl

theorem precedence_big_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.setBigUint64(10,1n,true);});"# = some false := by kernel_rfl

theorem precedence_unsafe : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.setFloat32(Infinity,8);});"# = some true := by kernel_rfl

theorem precedence_unsafe_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.setFloat32(Infinity,8);});"# = some false := by kernel_rfl

theorem precedence_missing : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(TypeError,function(){d.getInt32();});"# = some true := by kernel_rfl

theorem precedence_missing_wrong : checked r#"var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);assert.throws(RangeError,function(){d.getInt32();});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewDetach.Controls

#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_negative
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_negative_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_oversize
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_oversize_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_little
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_little_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_big
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_big_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_unsafe
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_unsafe_wrong
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_missing
#print axioms JsProof.Test262.DataViewDetach.Controls.precedence_missing_wrong

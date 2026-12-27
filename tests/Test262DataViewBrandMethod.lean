import Test262DataViewBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewBrand.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem method_get : checked r#"var f=DataView.prototype.getInt8;assert.throws(TypeError,function(){f.call(null);});assert.throws(TypeError,function(){f.call({});});"# = some true := by kernel_rfl

theorem method_get_live : checked r#"var f=DataView.prototype.getInt8;assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem method_put : checked r#"var f=DataView.prototype.setFloat32;assert.throws(TypeError,function(){f.call(null);});assert.throws(TypeError,function(){f.call({});});"# = some true := by kernel_rfl

theorem method_put_live : checked r#"var f=DataView.prototype.setFloat32;assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem method_long : checked r#"var f=DataView.prototype.getBigInt64;assert.throws(TypeError,function(){f.call(null);});assert.throws(TypeError,function(){f.call({});});"# = some true := by kernel_rfl

theorem method_long_live : checked r#"var f=DataView.prototype.getBigInt64;assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem method_float : checked r#"var f=DataView.prototype.getFloat16;assert.throws(TypeError,function(){f.call(null);});assert.throws(TypeError,function(){f.call({});});"# = some true := by kernel_rfl

theorem method_float_live : checked r#"var f=DataView.prototype.getFloat16;assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(8),0,8));});"# = some false := by kernel_rfl

theorem method_wrong_error : checked r#"var f=DataView.prototype.setBigUint64;assert.throws(RangeError,()=>f.call(true));"# = some false := by kernel_rfl

theorem method_late : checked r#"var f=DataView.prototype.getUint16;assert.throws(TypeError,function(){f.call(0);});assert.throws(TypeError,()=>f.call(new DataView(new ArrayBuffer(8),0,8)));"# = some false := by kernel_rfl

theorem method_late_reverse : checked r#"var f=DataView.prototype.getUint32;assert.throws(TypeError,()=>f.call(new DataView(new ArrayBuffer(8),0,8)));assert.throws(TypeError,function(){f.call([]);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBrand.Controls

#print axioms JsProof.Test262.DataViewBrand.Controls.method_get
#print axioms JsProof.Test262.DataViewBrand.Controls.method_get_live
#print axioms JsProof.Test262.DataViewBrand.Controls.method_put
#print axioms JsProof.Test262.DataViewBrand.Controls.method_put_live
#print axioms JsProof.Test262.DataViewBrand.Controls.method_long
#print axioms JsProof.Test262.DataViewBrand.Controls.method_long_live
#print axioms JsProof.Test262.DataViewBrand.Controls.method_float
#print axioms JsProof.Test262.DataViewBrand.Controls.method_float_live
#print axioms JsProof.Test262.DataViewBrand.Controls.method_wrong_error
#print axioms JsProof.Test262.DataViewBrand.Controls.method_late
#print axioms JsProof.Test262.DataViewBrand.Controls.method_late_reverse

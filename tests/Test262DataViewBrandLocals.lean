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

theorem locals_boolean : checked r#"var read=DataView.prototype.getFloat64;var a=false;var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_sym : checked r#"var read=DataView.prototype.getFloat64;var a=Symbol();var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_big : checked r#"var read=DataView.prototype.getFloat64;var a=1n;var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_number : checked r#"var read=DataView.prototype.getFloat64;var a=42;var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_text : checked r#"var read=DataView.prototype.getFloat64;var a='x';var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_typed : checked r#"var read=DataView.prototype.getFloat64;var a=new Int8Array(2);var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_buffer : checked r#"var read=DataView.prototype.getFloat64;var a=new ArrayBuffer(8);var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_func : checked r#"var read=DataView.prototype.getFloat64;var a=function(){};var b=a;assert.throws(TypeError,function(){read.call(a);});assert.throws(TypeError,()=>read.call(b));"# = some true := by kernel_rfl

theorem locals_live : checked r#"var read=DataView.prototype.getFloat64;var a=new DataView(new ArrayBuffer(8),0,8);var b=a;assert.throws(TypeError,()=>read.call(b));"# = some false := by kernel_rfl

theorem locals_same_buffer : checked r#"var read=DataView.prototype.getFloat64;var b=new ArrayBuffer(16);assert.throws(TypeError,function(){read.call(b);});var v=new DataView(b,1,8);assert.throws(TypeError,function(){read.call(v);});"# = some false := by kernel_rfl

theorem locals_order : checked r#"var read=DataView.prototype.getFloat64;var s=Symbol('=>');assert.throws(TypeError,()=>read.call(s));assert.throws(TypeError,function(){read.call(new Int8Array());});assert.throws(TypeError,function(){read.call(new ArrayBuffer(0));});"# = some true := by kernel_rfl

theorem locals_duplicate : checked r#"var read=DataView.prototype.getFloat64;var x=[];var x=new DataView(new ArrayBuffer(8),0,8);assert.throws(TypeError,function(){read.call(x);});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewBrand.Controls

#print axioms JsProof.Test262.DataViewBrand.Controls.locals_boolean
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_sym
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_big
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_number
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_text
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_typed
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_buffer
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_func
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_live
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_same_buffer
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_order
#print axioms JsProof.Test262.DataViewBrand.Controls.locals_duplicate

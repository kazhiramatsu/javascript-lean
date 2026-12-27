import Test262DataViewBrand
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewBrand.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_object : accepted "var Object=DataView.prototype.getInt8;assert.throws(TypeError,function(){Object.call(1);});" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert=DataView.prototype.getInt8;assert.throws(TypeError,function(){assert.call(1);});" = false := by kernel_rfl

theorem shadow_data : accepted "var DataView=DataView.prototype.getUint8;assert.throws(TypeError,function(){DataView.call({});});" = false := by kernel_rfl

theorem reserved : accepted "var read=DataView.prototype.getFloat64;var arguments=1;assert.throws(TypeError,function(){read.call(arguments);});" = false := by kernel_rfl

theorem wrong_reference : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,function(){x.call(null);});" = false := by kernel_rfl

theorem other_view : accepted "var read=Int8Array.prototype.getFloat64;assert.throws(TypeError,function(){read.call(null);});" = false := by kernel_rfl

theorem mismatch_descriptor : accepted "var g=Object.getOwnPropertyDescriptor(DataView.prototype,'getInt8').get;assert.throws(TypeError,function(){g.call([]);});" = false := by kernel_rfl

theorem no_method : accepted "var f=DataView.prototype.byteOffset;assert.throws(TypeError,function(){f.call([]);});" = false := by kernel_rfl

theorem clamped : accepted "var f=DataView.prototype.getUint8Clamped;assert.throws(TypeError,function(){f.call(1);});" = false := by kernel_rfl

theorem wrong_mode : accepted "var f=DataView.prototype.getFloat128;assert.throws(TypeError,function(){f.call(1);});" = false := by kernel_rfl

theorem no_assertions : accepted "var read=DataView.prototype.getFloat64;var x=[];" = false := by kernel_rfl

theorem arrow_newline : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,()\n=>read.call(1));" = false := by kernel_rfl

theorem arrow_cr : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,()\r=>read.call(1));" = false := by kernel_rfl

theorem arrow_split : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,()= >read.call(1));" = false := by kernel_rfl

theorem question : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,()?read.call(1));" = false := by kernel_rfl

theorem trailing : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,function(){read.call([]);});throw 1;" = false := by kernel_rfl

theorem harness_alias : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,function(){read.call(TypedArray);});" = false := by kernel_rfl

theorem extra_argument : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,()=>read.call([],0));" = false := by kernel_rfl

theorem fn_used_as_this : accepted "var read=DataView.prototype.getFloat64;assert.throws(TypeError,function(){read.call(read);});" = false := by kernel_rfl

theorem hidden_fn : accepted "var read=DataView.prototype.getFloat64;var read={};assert.throws(TypeError,function(){read.call(read);});" = false := by kernel_rfl

end JsProof.Test262.DataViewBrand.Boundary

#print axioms JsProof.Test262.DataViewBrand.Boundary.shadow_object
#print axioms JsProof.Test262.DataViewBrand.Boundary.shadow_assert
#print axioms JsProof.Test262.DataViewBrand.Boundary.shadow_data
#print axioms JsProof.Test262.DataViewBrand.Boundary.reserved
#print axioms JsProof.Test262.DataViewBrand.Boundary.wrong_reference
#print axioms JsProof.Test262.DataViewBrand.Boundary.other_view
#print axioms JsProof.Test262.DataViewBrand.Boundary.mismatch_descriptor
#print axioms JsProof.Test262.DataViewBrand.Boundary.no_method
#print axioms JsProof.Test262.DataViewBrand.Boundary.clamped
#print axioms JsProof.Test262.DataViewBrand.Boundary.wrong_mode
#print axioms JsProof.Test262.DataViewBrand.Boundary.no_assertions
#print axioms JsProof.Test262.DataViewBrand.Boundary.arrow_newline
#print axioms JsProof.Test262.DataViewBrand.Boundary.arrow_cr
#print axioms JsProof.Test262.DataViewBrand.Boundary.arrow_split
#print axioms JsProof.Test262.DataViewBrand.Boundary.question
#print axioms JsProof.Test262.DataViewBrand.Boundary.trailing
#print axioms JsProof.Test262.DataViewBrand.Boundary.harness_alias
#print axioms JsProof.Test262.DataViewBrand.Boundary.extra_argument
#print axioms JsProof.Test262.DataViewBrand.Boundary.fn_used_as_this
#print axioms JsProof.Test262.DataViewBrand.Boundary.hidden_fn

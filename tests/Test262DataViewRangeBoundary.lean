import Test262DataViewRange
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewRange.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_observations : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);" = false := by kernel_rfl

theorem shadow_dataview : accepted "var DataView=0;var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteLength,8);" = false := by kernel_rfl

theorem shadow_error : accepted "var Test262Error=0;var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getInt8(99);});" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert=1;var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getInt8(99);});" = false := by kernel_rfl

theorem shadow_symbol : accepted "var Symbol=1;var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(RangeError,function(){d.getInt8(99);});" = false := by kernel_rfl

theorem arrow_cr : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()\r=>d.getUint8(0n));" = false := by kernel_rfl

theorem arrow_comment : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()/*\n*/=>d.getUint8(0n));" = false := by kernel_rfl

theorem arrow_gap : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.throws(TypeError,()= >d.getUint8(0n));" = false := by kernel_rfl

theorem throw_line : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw\nnew Test262Error();}};assert.throws(Test262Error,function(){d.getInt8(v);});" = false := by kernel_rfl

theorem throw_line_crlf : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw\r\nnew Test262Error();}};assert.throws(Test262Error,function(){d.getInt8(v);});" = false := by kernel_rfl

theorem throw_comment : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){throw/*\n*/new Test262Error();}};assert.throws(Test262Error,function(){d.getInt8(v);});" = false := by kernel_rfl

theorem extra_body : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);var v={valueOf(){v=1;throw new Test262Error();}};assert.throws(Test262Error,function(){d.getInt8(v);});" = false := by kernel_rfl

theorem lexical_suffix : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt32(0),01n);" = false := by kernel_rfl

theorem separated_bigint : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt32(0),0 n);" = false := by kernel_rfl

theorem other_order : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getInt32(0,1),0);" = false := by kernel_rfl

theorem trailing : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.buffer,b);throw 0;" = false := by kernel_rfl

theorem too_large : accepted "var b=new ArrayBuffer(4097);var d=new DataView(b,3,8);assert.sameValue(d.byteLength,8);" = false := by kernel_rfl

theorem bad_method : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.getUint8Clamped(0),0);" = false := by kernel_rfl

theorem unknown_override : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,3,8);d.getInt8=0;assert.throws(TypeError,()=>d.getInt8(0));" = false := by kernel_rfl

theorem detacher_alias : accepted "var $DETACHBUFFER=1;var b=new ArrayBuffer(16);var d=new DataView(b,3,8);assert.sameValue(d.byteLength,8);" = false := by kernel_rfl

end JsProof.Test262.DataViewRange.Boundary

#print axioms JsProof.Test262.DataViewRange.Boundary.no_observations
#print axioms JsProof.Test262.DataViewRange.Boundary.shadow_dataview
#print axioms JsProof.Test262.DataViewRange.Boundary.shadow_error
#print axioms JsProof.Test262.DataViewRange.Boundary.shadow_assert
#print axioms JsProof.Test262.DataViewRange.Boundary.shadow_symbol
#print axioms JsProof.Test262.DataViewRange.Boundary.arrow_cr
#print axioms JsProof.Test262.DataViewRange.Boundary.arrow_comment
#print axioms JsProof.Test262.DataViewRange.Boundary.arrow_gap
#print axioms JsProof.Test262.DataViewRange.Boundary.throw_line
#print axioms JsProof.Test262.DataViewRange.Boundary.throw_line_crlf
#print axioms JsProof.Test262.DataViewRange.Boundary.throw_comment
#print axioms JsProof.Test262.DataViewRange.Boundary.extra_body
#print axioms JsProof.Test262.DataViewRange.Boundary.lexical_suffix
#print axioms JsProof.Test262.DataViewRange.Boundary.separated_bigint
#print axioms JsProof.Test262.DataViewRange.Boundary.other_order
#print axioms JsProof.Test262.DataViewRange.Boundary.trailing
#print axioms JsProof.Test262.DataViewRange.Boundary.too_large
#print axioms JsProof.Test262.DataViewRange.Boundary.bad_method
#print axioms JsProof.Test262.DataViewRange.Boundary.unknown_override
#print axioms JsProof.Test262.DataViewRange.Boundary.detacher_alias

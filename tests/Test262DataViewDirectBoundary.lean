import Test262DataViewDirect
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewDirect.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem invalid_fn : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(x){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem restricted_throw : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw\nnew Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem restricted_comment : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw/*\r*/new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem invalid_shift : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(...buf,poison); });" = false := by kernel_rfl

theorem called_helper : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { other();new DataView(buf,poison); });" = false := by kernel_rfl

theorem wrong_test : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new TypeError(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem wrong_proto : accepted "var buf = new ArrayBuffer(5); var poison = { other: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem wrong_assert : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.fails(Test262Error, function() { new DataView(buf,poison); });" = false := by kernel_rfl

theorem unparsed_tail : accepted "var buf = new ArrayBuffer(5); var poison = { valueOf: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function() { new DataView(buf,poison); }); omitted();" = false := by kernel_rfl

theorem invalid_keyword : accepted "var buf = new ArrayBuffer(5); var throw = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem shadow_intrinsic : accepted "var DataView = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem shadow_buffer_ctor : accepted "var ArrayBuffer = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem shadow_harness : accepted "var Test262Error = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem shadow_error : accepted "var RangeError = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem also_assign : accepted "var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3,4); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem invalid_member : accepted "var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.bad, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem computed_name : accepted "var buf = new ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read['buffer'], buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem unknown_order : accepted "var buf = new ArrayBuffer(5); var read = new DataView((buf),1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem bad_declaration : accepted "var buf = new ArrayBuffer(5); const read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem invalid_numeric : accepted "var buf = new ArrayBuffer(5); var read = new DataView(buf,01,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem wrong_balance : accepted "var buf = new ArrayBuffer(5); var read = new DataView(buf,- 1n n,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem invalid_new : accepted "var buf = ArrayBuffer(5); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem nonliteral_sab : accepted "var buf = new SharedArrayBuffer(n); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

theorem unsupported_resize : accepted "var buf = new ArrayBuffer(5,{maxByteLength:8}); var read = new DataView(buf,1,3); var other = new DataView(buf,2,1); assert.sameValue(read.buffer, buf);assert.sameValue(other.buffer, buf);assert.sameValue(read.constructor, DataView);" = false := by kernel_rfl

end JsProof.Test262.DataViewDirect.Boundary

#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_fn
#print axioms JsProof.Test262.DataViewDirect.Boundary.restricted_throw
#print axioms JsProof.Test262.DataViewDirect.Boundary.restricted_comment
#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_shift
#print axioms JsProof.Test262.DataViewDirect.Boundary.called_helper
#print axioms JsProof.Test262.DataViewDirect.Boundary.wrong_test
#print axioms JsProof.Test262.DataViewDirect.Boundary.wrong_proto
#print axioms JsProof.Test262.DataViewDirect.Boundary.wrong_assert
#print axioms JsProof.Test262.DataViewDirect.Boundary.unparsed_tail
#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_keyword
#print axioms JsProof.Test262.DataViewDirect.Boundary.shadow_intrinsic
#print axioms JsProof.Test262.DataViewDirect.Boundary.shadow_buffer_ctor
#print axioms JsProof.Test262.DataViewDirect.Boundary.shadow_harness
#print axioms JsProof.Test262.DataViewDirect.Boundary.shadow_error
#print axioms JsProof.Test262.DataViewDirect.Boundary.also_assign
#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_member
#print axioms JsProof.Test262.DataViewDirect.Boundary.computed_name
#print axioms JsProof.Test262.DataViewDirect.Boundary.unknown_order
#print axioms JsProof.Test262.DataViewDirect.Boundary.bad_declaration
#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_numeric
#print axioms JsProof.Test262.DataViewDirect.Boundary.wrong_balance
#print axioms JsProof.Test262.DataViewDirect.Boundary.invalid_new
#print axioms JsProof.Test262.DataViewDirect.Boundary.nonliteral_sab
#print axioms JsProof.Test262.DataViewDirect.Boundary.unsupported_resize

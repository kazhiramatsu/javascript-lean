import Test262TypedArrayConversion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayConversion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem offset : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x,1);assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem same_type : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.set(d);assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem transfer_exclusion : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float32Array){return;}var from=new Float64Array([x]);var to=new T([s]);to.set(from);assert.sameValue(to[0],y);});" = false := by kernel_rfl

theorem source_element : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float32Array([x]);var to=new T([s]);to.set(from);assert.sameValue(to[0],y);});" = false := by kernel_rfl

theorem source_identity : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float64Array([x]);var to=new T([s]);to.set(to);assert.sameValue(to[0],y);});" = false := by kernel_rfl

theorem source_written : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float64Array([x]);var to=new T([s]);from[0]=s;to.set(from);assert.sameValue(to[0],y);});" = false := by kernel_rfl

theorem helper_binding : accepted "testTypedArrayConversions(other,function(T,x,y,s){var d=new T([s]);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem overlap : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var y=new T([s]);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem extra_statement : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x);assert.sameValue(d[0],y);});throw 1;" = false := by kernel_rfl

theorem message_call : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x);assert.sameValue(d[0],y,d.fill(1));});" = false := by kernel_rfl

theorem helper_arity : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s,z){var d=new T([s]);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem method_changed : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.setPrototypeOf(d,null);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

end JsProof.Test262.TypedArrayConversion.Boundary

#print axioms JsProof.Test262.TypedArrayConversion.Boundary.offset
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.same_type
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.transfer_exclusion
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.source_element
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.source_identity
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.source_written
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.helper_binding
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.overlap
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.extra_statement
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.message_call
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.helper_arity
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.method_changed

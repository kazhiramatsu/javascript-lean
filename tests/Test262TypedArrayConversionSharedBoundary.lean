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

theorem call_shape : accepted "testTypedArrayConversions(byteConversionValues,(T,x,y,s)=>{var d=new T([s]);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem wrong_buffer : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(p);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem too_short : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(3);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem wrong_bool : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array&&T===Float32Array||(typeof Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem split_operator : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array| |T===Float32Array||(typeof Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem missing_typeof : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem shared_unused : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!==\"undefined\"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(q);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});" = false := by kernel_rfl

theorem helper_shadow : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var byteConversionValues=new T([s]);byteConversionValues[0]=x;assert.sameValue(byteConversionValues[0],y);});" = false := by kernel_rfl

theorem intrinsic_shadow : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var Object=new T([s]);Object[0]=x;assert.sameValue(Object[0],y);});" = false := by kernel_rfl

theorem reuse_name : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var x=new T([s]);x[0]=x;assert.sameValue(x[0],y);});" = false := by kernel_rfl

theorem reserved_name : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var eval=new T([s]);eval[0]=x;assert.sameValue(eval[0],y);});" = false := by kernel_rfl

end JsProof.Test262.TypedArrayConversion.Boundary

#print axioms JsProof.Test262.TypedArrayConversion.Boundary.call_shape
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.wrong_buffer
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.too_short
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.wrong_bool
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.split_operator
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.missing_typeof
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.shared_unused
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.helper_shadow
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.intrinsic_shadow
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.reuse_name
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.reserved_name

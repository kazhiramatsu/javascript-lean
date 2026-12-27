import Test262TypedArrayConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem transfer_float_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float64Array([x]);var to=new T([s]);to.set(from);assert.sameValue(to[0],y);});"# = some true := by kernel_rfl

theorem transfer_float_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float64Array([x]);var to=new T([s]);to.set(from);assert.sameValue(to[0],s);});"# = some false := by kernel_rfl

theorem transfer_float_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array){return;}var from=new Float64Array([x]);var to=new T([s]);to.set(from);assert.sameValue(to[0],null);});"# = some false := by kernel_rfl

theorem transfer_shared : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!=="undefined"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});"# = some true := by kernel_rfl

theorem transfer_wrong_first : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!=="undefined"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],s);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});"# = some false := by kernel_rfl

theorem transfer_wrong_second : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!=="undefined"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],null);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],y);});"# = some false := by kernel_rfl

theorem transfer_wrong_last : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){if(T===Float64Array||T===Float32Array||(typeof Float16Array!=="undefined"&&T===Float16Array)||T===Uint8ClampedArray){return;}if(T===Int32Array){return;}var m,u,v;m=new SharedArrayBuffer(4);u=new Int32Array(m);u[0]=x;v=new T([s]);v.set(u);assert.sameValue(v[0],y);m=new SharedArrayBuffer(4);u=new Int32Array([x]);v=new T(m);v[0]=s;v.set(u);assert.sameValue(v[0],y);var p=new SharedArrayBuffer(4);var q=new SharedArrayBuffer(4);u=new Int32Array(p);u[0]=x;v=new T(q);v[0]=s;v.set(u);assert.sameValue(v[0],s);});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConversion.Controls

#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_float_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_float_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_float_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_shared
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_wrong_first
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_wrong_second
#print axioms JsProof.Test262.TypedArrayConversion.Controls.transfer_wrong_last

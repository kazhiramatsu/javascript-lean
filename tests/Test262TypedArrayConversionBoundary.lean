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

theorem array_index : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[1]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem array_seen : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[0]=x;assert.sameValue(d[1],y);});" = false := by kernel_rfl

theorem wrong_store : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[0]=y;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem wrong_seed : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([y]);d[0]=x;assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem callback_escape : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return d;});assert.sameValue(z[0],y);});" = false := by kernel_rfl

theorem callback_break : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return\nx;});assert.sameValue(z[0],y);});" = false := by kernel_rfl

theorem callback_write : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){d[0]=x;return x;});assert.sameValue(z[0],y);});" = false := by kernel_rfl

theorem callback_result : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return x;});assert.sameValue(d[0],y);});" = false := by kernel_rfl

theorem descriptor_negative : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'-0',{value:x});assert.sameValue(d[0],y);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem descriptor_blocked : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{value:x,writable:false});assert.sameValue(d[0],y);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem descriptor_get : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{get:function(){return x;}});assert.sameValue(d[0],y);},null,null,[\"immutable\"]);" = false := by kernel_rfl

theorem extra_args : accepted "testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{value:x});assert.sameValue(d[0],y);},null,null,[\"resizable\"]);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayConversion.Boundary

#print axioms JsProof.Test262.TypedArrayConversion.Boundary.array_index
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.array_seen
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.wrong_store
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.wrong_seed
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.callback_escape
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.callback_break
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.callback_write
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.callback_result
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.descriptor_negative
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.descriptor_blocked
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.descriptor_get
#print axioms JsProof.Test262.TypedArrayConversion.Boundary.extra_args

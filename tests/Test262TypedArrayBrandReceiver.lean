import Test262TypedArrayBrand
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayBrands.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem receiver_null : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(null,c);});"# = some true := by kernel_rfl

theorem receiver_undef : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(undefined,c);});"# = some true := by kernel_rfl

theorem receiver_number : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(-0,c);});"# = some true := by kernel_rfl

theorem receiver_flag : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(true,c);});"# = some true := by kernel_rfl

theorem receiver_bigint : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(1n,c);});"# = some true := by kernel_rfl

theorem receiver_string : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call('1',c);});"# = some true := by kernel_rfl

theorem receiver_symbol : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(Symbol('s'),c);});"# = some true := by kernel_rfl

theorem receiver_plain : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call({},c);});"# = some true := by kernel_rfl

theorem receiver_array : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call([],c);});"# = some true := by kernel_rfl

theorem receiver_buffer : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(new ArrayBuffer(4),c);});"# = some true := by kernel_rfl

theorem receiver_view : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(new DataView(new ArrayBuffer(5),1,4),c);});"# = some true := by kernel_rfl

theorem receiver_proto : checked r#"var f=TypedArray.prototype.map;var c=function(){};assert.throws(TypeError,function(){f.call(TypedArray.prototype,c);});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_null
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_undef
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_number
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_flag
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_bigint
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_string
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_symbol
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_plain
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_array
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_buffer
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_view
#print axioms JsProof.Test262.TypedArrayBrands.Controls.receiver_proto

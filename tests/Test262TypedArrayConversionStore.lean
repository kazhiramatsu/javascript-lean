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

theorem store_created : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y){var d=new T([x]);assert.sameValue(d[0],y);});"# = some true := by kernel_rfl

theorem store_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y){var d=new T([x]);assert.sameValue(d[0],null);});"# = some false := by kernel_rfl

theorem store_index_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[0]=x;assert.sameValue(d[0],y);});"# = some true := by kernel_rfl

theorem store_index_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[0]=x;assert.sameValue(d[0],s);});"# = some false := by kernel_rfl

theorem store_index_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d[0]=x;assert.sameValue(d[0],null);});"# = some false := by kernel_rfl

theorem store_define_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{value:x});assert.sameValue(d[0],y);},null,null,["immutable"]);"# = some true := by kernel_rfl

theorem store_define_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{value:x});assert.sameValue(d[0],s);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem store_define_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);Object.defineProperty(d,'0',{value:x});assert.sameValue(d[0],null);},null,null,["immutable"]);"# = some false := by kernel_rfl

theorem store_fill_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x);assert.sameValue(d[0],y);});"# = some true := by kernel_rfl

theorem store_fill_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x);assert.sameValue(d[0],s);});"# = some false := by kernel_rfl

theorem store_fill_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.fill(x);assert.sameValue(d[0],null);});"# = some false := by kernel_rfl

theorem store_array_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.set([x]);assert.sameValue(d[0],y);});"# = some true := by kernel_rfl

theorem store_array_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.set([x]);assert.sameValue(d[0],s);});"# = some false := by kernel_rfl

theorem store_array_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);d.set([x]);assert.sameValue(d[0],null);});"# = some false := by kernel_rfl

theorem store_map_y : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return x;});assert.sameValue(z[0],y);});"# = some true := by kernel_rfl

theorem store_map_s : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return x;});assert.sameValue(z[0],s);});"# = some false := by kernel_rfl

theorem store_map_null : checked r#"testTypedArrayConversions(byteConversionValues,function(T,x,y,s){var d=new T([s]);var z=d.map(function(){return x;});assert.sameValue(z[0],null);});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayConversion.Controls

#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_created
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_index_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_index_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_index_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_define_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_define_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_define_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_fill_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_fill_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_fill_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_array_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_array_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_array_null
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_map_y
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_map_s
#print axioms JsProof.Test262.TypedArrayConversion.Controls.store_map_null

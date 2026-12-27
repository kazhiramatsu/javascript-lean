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

theorem order_comparator : checked r#"var f=TypedArray.prototype.sort;var v=new Int8Array(4);assert.throws(TypeError,function(){f.call(v,1);});"# = some true := by kernel_rfl

theorem order_comparator_wrong : checked r#"var f=TypedArray.prototype.sort;var v=new Int8Array(4);assert.sameValue(f.call(v,1),undefined);"# = some false := by kernel_rfl

theorem order_after_arg : checked r#"var f=TypedArray.prototype.subarray;assert.throws(TypeError,function(){f.call([],new Int8Array(1));});"# = some true := by kernel_rfl

theorem order_set : checked r#"var f=TypedArray.prototype.set;assert.throws(TypeError,function(){f.call(null,new Int8Array(1),0);});"# = some true := by kernel_rfl

theorem order_alias : checked r#"var f=TypedArray.prototype.keys;var m=f;assert.throws(TypeError,function(){m.call({});});"# = some true := by kernel_rfl

theorem order_two : checked r#"var f=TypedArray.prototype.findIndex;assert.throws(TypeError,function(){f.call(true);});assert.sameValue(f.length,1);"# = some true := by kernel_rfl

theorem order_bad_after : checked r#"var f=TypedArray.prototype.findIndex;assert.throws(TypeError,function(){f.call(true);});assert.sameValue(f.length,2);"# = some false := by kernel_rfl

theorem order_bad_before : checked r#"var f=TypedArray.prototype.findIndex;assert.sameValue(f.length,2);assert.throws(TypeError,function(){f.call(true);});"# = some false := by kernel_rfl

theorem order_member : checked r#"var f=TypedArray.prototype.findlast;assert.throws(TypeError,function(){f.call(missing);});"# = some true := by kernel_rfl

theorem order_direct : checked r#"var f=TypedArray.prototype.findlast;assert.throws(TypeError,function(){f(new Int8Array(1));});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_comparator
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_comparator_wrong
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_after_arg
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_set
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_alias
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_two
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_bad_after
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_bad_before
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_member
#print axioms JsProof.Test262.TypedArrayBrands.Controls.order_direct

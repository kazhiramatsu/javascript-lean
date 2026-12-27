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

theorem factory_species : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get;var a={};assert.sameValue(g.call(a),a);"# = some true := by kernel_rfl

theorem factory_other : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get;var a={};assert.sameValue(g.call(a),{});"# = some false := by kernel_rfl

theorem factory_minus : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get;assert.sameValue(g.call(-0),-0);"# = some true := by kernel_rfl

theorem factory_signed : checked r#"var g=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species).get;assert.sameValue(g.call(-0),0);"# = some false := by kernel_rfl

theorem factory_ctor : checked r#"assert.throws(TypeError,function(){new TypedArray({});});"# = some true := by kernel_rfl

theorem factory_abstract : checked r#"assert.throws(TypeError,function(){TypedArray(1.1);});"# = some true := by kernel_rfl

theorem factory_construct_from : checked r#"assert.throws(TypeError,function(){TypedArray.from([]);});"# = some true := by kernel_rfl

theorem factory_construct_of : checked r#"assert.throws(TypeError,function(){TypedArray.of(3);});"# = some true := by kernel_rfl

theorem factory_unbound : checked r#"var m=TypedArray.from;assert.throws(TypeError,function(){m([]);});"# = some true := by kernel_rfl

theorem factory_non_constructor : checked r#"var c={ f(){} }.f;assert.throws(TypeError,function(){TypedArray.of.call(c,1);});"# = some true := by kernel_rfl

theorem factory_method_not_constructor : checked r#"var f=TypedArray.prototype.map;assert.throws(TypeError,function(){new f();});"# = some true := by kernel_rfl

theorem factory_ordinary_decl : checked r#"var f=TypedArray.prototype.keys;assert.sameValue(typeof f,'object');"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_species
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_other
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_minus
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_signed
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_ctor
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_abstract
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_construct_from
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_construct_of
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_unbound
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_non_constructor
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_method_not_constructor
#print axioms JsProof.Test262.TypedArrayBrands.Controls.factory_ordinary_decl

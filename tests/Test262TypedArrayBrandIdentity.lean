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

theorem identity_abstract : checked r#"assert.sameValue(TypedArray.prototype.constructor,TypedArray);"# = some true := by kernel_rfl

theorem identity_iterator : checked r#"assert.sameValue(TypedArray.prototype[Symbol.iterator],TypedArray.prototype.values);"# = some true := by kernel_rfl

theorem identity_iterator_wrong : checked r#"assert.sameValue(TypedArray.prototype[Symbol.iterator],TypedArray.prototype.keys);"# = some false := by kernel_rfl

theorem identity_distinct : checked r#"var f=TypedArray.prototype.map;assert.sameValue(f,TypedArray.prototype.filter);"# = some false := by kernel_rfl

theorem identity_alias : checked r#"var f=TypedArray.prototype.copyWithin;assert.sameValue(f,TypedArray.prototype.copyWithin);"# = some true := by kernel_rfl

theorem identity_inherited : checked r#"var toLocaleString=TypedArray.prototype.toLocaleString;assert.throws(TypeError,function(){toLocaleString();});"# = some true := by kernel_rfl

theorem identity_findLast : checked r#"var f=TypedArray.prototype.findLast;assert.sameValue(typeof f,'function');"# = some true := by kernel_rfl

theorem identity_wrong_case : checked r#"var f=TypedArray.prototype.findlast;assert.sameValue(typeof f,'function');"# = some false := by kernel_rfl

theorem identity_missing : checked r#"var f=TypedArray.prototype.findlast;assert.sameValue(typeof f,'undefined');assert.throws(TypeError,function(){f.call({},unknown);});"# = some true := by kernel_rfl

theorem identity_proto_length : checked r#"assert.throws(TypeError,function(){TypedArray.prototype.length;});"# = some true := by kernel_rfl

theorem identity_proto_tag : checked r#"assert.sameValue(TypedArray.prototype[Symbol.toStringTag],undefined);"# = some true := by kernel_rfl

theorem identity_ctor : checked r#"assert.sameValue(typeof TypedArray,'function');"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Controls

#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_abstract
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_iterator
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_iterator_wrong
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_distinct
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_alias
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_inherited
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_findLast
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_wrong_case
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_missing
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_proto_length
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_proto_tag
#print axioms JsProof.Test262.TypedArrayBrands.Controls.identity_ctor

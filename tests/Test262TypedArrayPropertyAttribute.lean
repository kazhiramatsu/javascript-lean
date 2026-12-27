import Test262TypedArrayProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem attribute_locked : checked r#"verifyProperty(TypedArray,'prototype',{value:TypedArray.prototype,writable:false,enumerable:false,configurable:false});"# = some true := by kernel_rfl

theorem attribute_mutable : checked r#"verifyProperty(TypedArray,'prototype',{value:TypedArray.prototype,writable:true,enumerable:false,configurable:false});"# = some false := by kernel_rfl

theorem attribute_exposed : checked r#"verifyProperty(TypedArray,'prototype',{value:TypedArray.prototype,writable:false,enumerable:true,configurable:false});"# = some false := by kernel_rfl

theorem attribute_configurable : checked r#"verifyProperty(TypedArray,'prototype',{value:TypedArray.prototype,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem attribute_wrong_ref : checked r#"verifyProperty(TypedArray,'prototype',{value:TypedArray,writable:false,enumerable:false,configurable:false});"# = some false := by kernel_rfl

theorem attribute_aliased : checked r#"var base=TypedArray.prototype;assert.sameValue(typeof base.findLast,'function');verifyProperty(base,'findLast',{value:base.findLast,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem attribute_wrong_type : checked r#"assert.sameValue(typeof TypedArray.prototype.findLast,'object');verifyProperty(TypedArray.prototype,'findLast',{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem attribute_preceding_failure : checked r#"assert.sameValue(TypedArray.prototype.findLast.length,2);verifyProperty(TypedArray.prototype,'findLast',{writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem attribute_field_order : checked r#"verifyProperty(TypedArray.prototype.copyWithin,"length",{configurable:true,"value":2,enumerable:false,writable:false,});"# = some true := by kernel_rfl

theorem attribute_field_order_wrong : checked r#"verifyProperty(TypedArray.prototype.copyWithin,"length",{configurable:false,"value":2,enumerable:false,writable:false,});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayProperties.Controls

#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_locked
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_mutable
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_exposed
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_configurable
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_wrong_ref
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_aliased
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_wrong_type
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_preceding_failure
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_field_order
#print axioms JsProof.Test262.TypedArrayProperties.Controls.attribute_field_order_wrong

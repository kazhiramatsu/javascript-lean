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

theorem metadata_length_abstract : checked r#"verifyProperty(TypedArray,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_length_wrong_abstract : checked r#"verifyProperty(TypedArray,'length',{value:-0,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_name_abstract : checked r#"verifyProperty(TypedArray,'name',{value:'TypedArray',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_name_wrong_abstract : checked r#"verifyProperty(TypedArray,'name',{value:'TypedArrayx',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_length_static : checked r#"verifyProperty(TypedArray.from,'length',{value:1,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_length_wrong_static : checked r#"verifyProperty(TypedArray.from,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_name_static : checked r#"verifyProperty(TypedArray.from,'name',{value:'from',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_name_wrong_static : checked r#"verifyProperty(TypedArray.from,'name',{value:'fromx',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_length_copy : checked r#"verifyProperty(TypedArray.prototype.copyWithin,'length',{value:2,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_length_wrong_copy : checked r#"verifyProperty(TypedArray.prototype.copyWithin,'length',{value:1,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_name_copy : checked r#"verifyProperty(TypedArray.prototype.copyWithin,'name',{value:'copyWithin',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_name_wrong_copy : checked r#"verifyProperty(TypedArray.prototype.copyWithin,'name',{value:'copyWithinx',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_length_generic : checked r#"verifyProperty(TypedArray.prototype.toString,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_length_wrong_generic : checked r#"verifyProperty(TypedArray.prototype.toString,'length',{value:-0,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem metadata_name_generic : checked r#"verifyProperty(TypedArray.prototype.toString,'name',{value:'toString',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem metadata_name_wrong_generic : checked r#"verifyProperty(TypedArray.prototype.toString,'name',{value:'toStringx',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayProperties.Controls

#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_abstract
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_wrong_abstract
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_abstract
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_wrong_abstract
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_static
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_wrong_static
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_static
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_wrong_static
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_copy
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_wrong_copy
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_copy
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_wrong_copy
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_generic
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_length_wrong_generic
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_generic
#print axioms JsProof.Test262.TypedArrayProperties.Controls.metadata_name_wrong_generic

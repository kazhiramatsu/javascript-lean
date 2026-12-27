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

theorem identity_iterator : checked r#"verifyProperty(TypedArray.prototype,Symbol.iterator,{value:TypedArray.prototype.values,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem identity_other_iterator : checked r#"verifyProperty(TypedArray.prototype,Symbol.iterator,{value:TypedArray.prototype.keys,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_locked_iterator : checked r#"verifyProperty(TypedArray.prototype,Symbol.iterator,{value:TypedArray.prototype.values,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_constructor : checked r#"verifyProperty(TypedArray.prototype,'constructor',{value:TypedArray,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem identity_other_constructor : checked r#"verifyProperty(TypedArray.prototype,'constructor',{value:TypedArray.prototype.keys,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_locked_constructor : checked r#"verifyProperty(TypedArray.prototype,'constructor',{value:TypedArray,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_shared : checked r#"verifyProperty(TypedArray.prototype,'toString',{value:Array.prototype.toString,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem identity_other_shared : checked r#"verifyProperty(TypedArray.prototype,'toString',{value:TypedArray.prototype.keys,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_locked_shared : checked r#"verifyProperty(TypedArray.prototype,'toString',{value:Array.prototype.toString,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_method : checked r#"verifyProperty(TypedArray.prototype,'copyWithin',{value:TypedArray.prototype.copyWithin,writable:true,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem identity_other_method : checked r#"verifyProperty(TypedArray.prototype,'copyWithin',{value:TypedArray.prototype.keys,writable:true,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem identity_locked_method : checked r#"verifyProperty(TypedArray.prototype,'copyWithin',{value:TypedArray.prototype.copyWithin,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayProperties.Controls

#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_iterator
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_other_iterator
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_locked_iterator
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_constructor
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_other_constructor
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_locked_constructor
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_shared
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_other_shared
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_locked_shared
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_method
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_other_method
#print axioms JsProof.Test262.TypedArrayProperties.Controls.identity_locked_method

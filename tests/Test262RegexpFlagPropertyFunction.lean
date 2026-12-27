import Test262RegexpFlagProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagProperty.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem function_alias : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;verifyProperty(view,'name',{enumerable:false,value:"get flags",configurable:true,writable:false});"# = some true := by kernel_rfl

theorem function_direct : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'global');assert.sameValue(view.get.length,0);verifyProperty(view.get,'length',{configurable:true,writable:false,enumerable:false});"# = some true := by kernel_rfl

theorem function_name : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(view.get.name,"get hasIndices");verifyProperty(view.get,"name",{writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem function_length : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'sticky').get;verifyProperty(view,'length',{value:0,configurable:true,writable:false,enumerable:false});"# = some true := by kernel_rfl

theorem function_wrong : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(view.get.name,"hasIndices");verifyProperty(view.get,"name",{writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem function_count : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'global');assert.sameValue(view.get.length,1);verifyProperty(view.get,'length',{configurable:true,writable:false,enumerable:false});"# = some false := by kernel_rfl

theorem function_write : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'sticky').get;verifyProperty(view,'length',{value:0,configurable:true,writable:true,enumerable:false});"# = some false := by kernel_rfl

theorem function_signed : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'sticky').get;verifyProperty(view,'length',{value:-0,configurable:true,writable:false,enumerable:false});"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagProperty.Controls

#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_alias
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_direct
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_name
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_length
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_wrong
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_count
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_write
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.function_signed

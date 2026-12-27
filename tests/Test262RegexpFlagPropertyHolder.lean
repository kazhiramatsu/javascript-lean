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

theorem holder_descriptor : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,"function");verifyProperty(RegExp.prototype,'unicode',{configurable:true,enumerable:false});"# = some true := by kernel_rfl

theorem holder_attributes : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll');assert.sameValue(view.enumerable,false);assert.sameValue(view.configurable,true);verifyProperty(RegExp.prototype,'dotAll',{enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem holder_visibility : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'dotAll');assert.sameValue(view.enumerable,false);assert.sameValue(view.configurable,true);verifyProperty(RegExp.prototype,'dotAll',{enumerable:true,configurable:true});"# = some false := by kernel_rfl

theorem holder_deletion : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,"function");verifyProperty(RegExp.prototype,'unicode',{configurable:false,enumerable:false});"# = some false := by kernel_rfl

theorem holder_set : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,null);assert.sameValue(typeof view.get,"function");verifyProperty(RegExp.prototype,'unicode',{configurable:true,enumerable:false});"# = some false := by kernel_rfl

theorem holder_type : checked r#"var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,"object");verifyProperty(RegExp.prototype,'unicode',{configurable:true,enumerable:false});"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagProperty.Controls

#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_descriptor
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_attributes
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_visibility
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_deletion
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_set
#print axioms JsProof.Test262.RegexpFlagProperty.Controls.holder_type

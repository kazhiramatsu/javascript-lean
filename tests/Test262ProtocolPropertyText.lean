import Test262ProtocolProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ProtocolProperty.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem text_arity : checked r#"verifyProperty(String.prototype[Symbol.iterator], 'length',{value:0,enumerable:false,configurable:true,writable:false,});"# = some true := by kernel_rfl

theorem text_name : checked r#"verifyProperty(String.prototype[Symbol.iterator], 'name',{value:'[Symbol.iterator]',enumerable:false,configurable:true,writable:false,});"# = some true := by kernel_rfl

theorem text_key : checked r#"verifyProperty(String.prototype,Symbol.iterator,{enumerable:false,configurable:true,writable:true,});"# = some true := by kernel_rfl

end JsProof.Test262.ProtocolProperty.Controls

#print axioms JsProof.Test262.ProtocolProperty.Controls.text_arity
#print axioms JsProof.Test262.ProtocolProperty.Controls.text_name
#print axioms JsProof.Test262.ProtocolProperty.Controls.text_key

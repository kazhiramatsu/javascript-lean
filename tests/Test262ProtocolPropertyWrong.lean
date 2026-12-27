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

theorem wrong_name : checked r#"verifyProperty(RegExp.prototype[Symbol.replace], 'name',{value:'replace',enumerable:false,configurable:true,writable:false,});"# = some false := by kernel_rfl

theorem wrong_length : checked r#"verifyProperty(RegExp.prototype[Symbol.replace], 'length',{value:1,enumerable:false,configurable:true,writable:false,});"# = some false := by kernel_rfl

theorem wrong_signed : checked r#"verifyProperty(String.prototype[Symbol.iterator], 'length',{value:-0,enumerable:false,configurable:true,writable:false,});"# = some false := by kernel_rfl

theorem wrong_attr : checked r#"verifyProperty(RegExp.prototype,Symbol.search,{writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

end JsProof.Test262.ProtocolProperty.Controls

#print axioms JsProof.Test262.ProtocolProperty.Controls.wrong_name
#print axioms JsProof.Test262.ProtocolProperty.Controls.wrong_length
#print axioms JsProof.Test262.ProtocolProperty.Controls.wrong_signed
#print axioms JsProof.Test262.ProtocolProperty.Controls.wrong_attr

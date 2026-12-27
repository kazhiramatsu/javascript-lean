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

theorem regexp_match : checked r#"verifyProperty(RegExp.prototype,Symbol.match,{enumerable:false,configurable:true,writable:true,});"# = some true := by kernel_rfl

theorem regexp_arity : checked r#"verifyProperty(RegExp.prototype[Symbol.split], 'length',{value:2,enumerable:false,configurable:true,writable:false,});"# = some true := by kernel_rfl

theorem regexp_name : checked r#"verifyProperty(RegExp.prototype[Symbol.matchAll], 'name',{value:'[Symbol.matchAll]',enumerable:false,configurable:true,writable:false,});"# = some true := by kernel_rfl

theorem regexp_search : checked r#"verifyProperty(RegExp.prototype[Symbol.search], 'length',{value:1,enumerable:false,configurable:true,writable:false,});"# = some true := by kernel_rfl

end JsProof.Test262.ProtocolProperty.Controls

#print axioms JsProof.Test262.ProtocolProperty.Controls.regexp_match
#print axioms JsProof.Test262.ProtocolProperty.Controls.regexp_arity
#print axioms JsProof.Test262.ProtocolProperty.Controls.regexp_name
#print axioms JsProof.Test262.ProtocolProperty.Controls.regexp_search

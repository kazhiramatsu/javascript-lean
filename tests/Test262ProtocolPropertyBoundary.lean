import Test262ProtocolProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProtocolProperty.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_string_key : accepted "verifyProperty(RegExp.prototype,'[Symbol.match]',{enumerable:false,configurable:true,writable:true,});" = false := by kernel_rfl

theorem excluded_root : accepted "verifyProperty(String.prototype[Symbol.match], 'name',{value:'x',enumerable:false,configurable:true,writable:false,});" = false := by kernel_rfl

theorem excluded_hook : accepted "verifyProperty(RegExp.prototype[Symbol.iterator], 'length',{value:0,enumerable:false,configurable:true,writable:false,});" = false := by kernel_rfl

theorem excluded_repeat : accepted "verifyProperty(String.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true,writable:true,});" = false := by kernel_rfl

theorem excluded_missing : accepted "verifyProperty(String.prototype,Symbol.iterator,{configurable:true});" = false := by kernel_rfl

theorem excluded_suffix : accepted "verifyProperty(RegExp.prototype,Symbol.split,{enumerable:false,configurable:true,writable:true,});void 0;" = false := by kernel_rfl

theorem excluded_accessor : accepted "verifyProperty(RegExp.prototype,Symbol.split,{enumerable:false,configurable:true,get writable(){return true;},});" = false := by kernel_rfl

end JsProof.Test262.ProtocolProperty.Boundary

#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_string_key
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_root
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_hook
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_repeat
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_missing
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_suffix
#print axioms JsProof.Test262.ProtocolProperty.Boundary.excluded_accessor

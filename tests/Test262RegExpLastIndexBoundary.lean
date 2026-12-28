import Test262RegExpLastIndex
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLastIndex.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_duplicate : accepted "var token = /(a)/y;\nverifyProperty(token,\"lastIndex\",{configurable:false,value:0,value:0,enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_missing : accepted "var token = /(a)/y;\nverifyProperty(token,\"lastIndex\",{configurable:false,enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_alias : accepted "var token = /(a)/y;\nverifyProperty(second,\"lastIndex\",{configurable:false,value:0,enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_key : accepted "var token = /(a)/y;\nverifyProperty(token,\"global\",{configurable:false,value:0,enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_options : accepted "var token = /(a)/y;\nverifyProperty(token,\"lastIndex\",{configurable:false,value:0,enumerable:false,writable:true,},{restore:true});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var verifyProperty = /(a)/y;\nverifyProperty(verifyProperty,\"lastIndex\",{configurable:false,value:0,enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_getter : accepted "var token = /(a)/y;\nverifyProperty(token,\"lastIndex\",{configurable:false,get value(){return 0;},enumerable:false,writable:true,});" = false := by kernel_rfl

theorem excluded_suffix : accepted "var token = /(a)/y;\nverifyProperty(token,\"lastIndex\",{configurable:false,value:0,enumerable:false,writable:true,});token.lastIndex=0;" = false := by kernel_rfl

end JsProof.Test262.RegExpLastIndex.Boundary

#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_options
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpLastIndex.Boundary.excluded_suffix

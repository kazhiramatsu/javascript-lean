import Test262IteratorProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorProperty.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var iterProto=Object.getPrototypeOf(new String()[Symbol.iterator]());verifyProperty(String.next,'name',{value:'next',configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_inherited : accepted "var iterProto=Object.getPrototypeOf(new String()[Symbol.iterator]());verifyProperty(iterProto,'name',{value:'next',configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_symbol : accepted "var iterProto=Object.getPrototypeOf('abc'[Symbol.iterator]());assert.sameValue(iterProto[Symbol.match],'String Iterator');verifyProperty(iterProto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false,});" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));verifyProperty(iterProto.next,'length',{value:0,value:0,configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_side_effect : accepted "var iterProto=Object.getPrototypeOf(new String()[Symbol.iterator]());verifyProperty(iterProto.next,'length',{value:doIt(),configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_extra : accepted "var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));assert.sameValue(typeof iterProto.next,'function');verifyProperty(iterProto,'next',{enumerable:false,writable:true,configurable:true});assert(false);" = false := by kernel_rfl

end JsProof.Test262.IteratorProperty.Boundary

#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_inherited
#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_symbol
#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_side_effect
#print axioms JsProof.Test262.IteratorProperty.Boundary.excluded_extra

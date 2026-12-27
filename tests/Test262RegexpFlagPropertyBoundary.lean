import Test262RegexpFlagProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlagProperty.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem array : accepted "var view=Object.getOwnPropertyDescriptor(Array.prototype,'global');assert.sameValue(view.get.length,0);verifyProperty(view.get,'length',{configurable:true,writable:false,enumerable:false});" = false := by kernel_rfl

theorem getter : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'source');assert.sameValue(view.get.length,0);verifyProperty(view.get,'length',{configurable:true,writable:false,enumerable:false});" = false := by kernel_rfl

theorem reference : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').set;verifyProperty(view,'name',{enumerable:false,value:\"get flags\",configurable:true,writable:false});" = false := by kernel_rfl

theorem holder : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,\"function\");verifyProperty(String.prototype,'unicode',{configurable:true,enumerable:false});" = false := by kernel_rfl

theorem key : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,\"function\");verifyProperty(RegExp.prototype,'sticky',{configurable:true,enumerable:false});" = false := by kernel_rfl

theorem extracted : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;verifyProperty(view.get,'name',{enumerable:false,value:\"get flags\",configurable:true,writable:false});" = false := by kernel_rfl

theorem other : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(view.get.name,\"get hasIndices\");verifyProperty(alias.get,\"name\",{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem shadow : accepted "var verifyProperty=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(verifyProperty.get.name,\"get hasIndices\");verifyProperty(verifyProperty.get,\"name\",{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem helper : accepted "var __String=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(__String.get.name,\"get hasIndices\");verifyProperty(__String.get,\"name\",{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

theorem duplicate : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'sticky').get;verifyProperty(view,'length',{value:0,value:1,configurable:true,writable:false,enumerable:false});" = false := by kernel_rfl

theorem live : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'sticky').get;verifyProperty(view,'length',{value:read(),configurable:true,writable:false,enumerable:false});" = false := by kernel_rfl

theorem restore : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(view.set,undefined);assert.sameValue(typeof view.get,\"function\");verifyProperty(RegExp.prototype,'unicode',{configurable:true,enumerable:false},{restore:true});" = false := by kernel_rfl

theorem tail : accepted "var view=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;verifyProperty(view,'name',{enumerable:false,value:\"get flags\",configurable:true,writable:false});verify();" = false := by kernel_rfl

end JsProof.Test262.RegexpFlagProperty.Boundary

#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.array
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.getter
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.reference
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.holder
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.key
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.extracted
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.other
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.shadow
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.helper
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.duplicate
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.live
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.restore
#print axioms JsProof.Test262.RegexpFlagProperty.Boundary.tail

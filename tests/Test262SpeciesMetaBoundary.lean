import Test262SpeciesMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesMeta.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SpeciesMeta.lexAll s | return false
  return (SpeciesMeta.parse ts).isSome

theorem excluded_alias : admitted r#"var prop = Object.getOwnPropertyDescriptor(RegExp.prototype, "global"); verifyProperty(other.get, "name", { writable:false, enumerable:false, configurable:true, value:"get global" });"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var prop = Object.getOwnPropertyDescriptor(RegExp.prototype, "missing"); verifyProperty(prop.get, "name", { writable:false, enumerable:false, configurable:true, value:"get global" });"# = false := by kernel_rfl
theorem excluded_widen : admitted r#"var d = Object.getOwnPropertyDescriptor(WeakMap, Symbol.species);verifyProperty(d.get, "name", { value:"get [Symbol.species]",enumerable:false,configurable:true,writable:false });"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var prop = Object.getOwnPropertyDescriptor(RegExp.prototype, "global"); verifyProperty(prop.get, "name", { writable:false,writable:true, enumerable:false, configurable:true, value:"get global" });"# = false := by kernel_rfl
theorem excluded_source : admitted r#"var d = Object.getOwnPropertyDescriptor(Map, Symbol.iterator);verifyProperty(d.get, "name", { value:"get [Symbol.species]",enumerable:false,configurable:true,writable:false });"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object = Object.getOwnPropertyDescriptor(RegExp.prototype, "global"); verifyProperty(Object.get, "name", { writable:false, enumerable:false, configurable:true, value:"get global" });"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert(Symbol !== undefined,"function");assert(Symbol.species !== undefined,"symbol");verifyProperty(Symbol,"species",{enumerable:false,configurable:false,writable:false});Symbol();"# = false := by kernel_rfl

#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_alias
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_unknown
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_widen
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_duplicate
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_source
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_shadow
#print axioms JsProof.Test262.SpeciesMeta.Boundary.excluded_extra

end JsProof.Test262.SpeciesMeta.Boundary

import Test262SpeciesMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesMeta.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := SpeciesMeta.lexAll s | none
  let c ← SpeciesMeta.parse ts
  return SpeciesMeta.check c

theorem wrong_prefix : checked r#"var prop = Object.getOwnPropertyDescriptor(RegExp.prototype, "global"); verifyProperty(prop.get, "name", { writable:false, enumerable:false, configurable:true, value:"global" });"# = some false := by kernel_rfl
theorem missing_brackets : checked r#"var d = Object.getOwnPropertyDescriptor(Map, Symbol.species);verifyProperty(d.get, "name", { value:"get Symbol.species",enumerable:false,configurable:true,writable:false });"# = some false := by kernel_rfl
theorem mutable : checked r#"assert(Symbol !== undefined,"function");assert(Symbol.species !== undefined,"symbol");verifyProperty(Symbol,"species",{enumerable:false,configurable:false,writable:true});"# = some false := by kernel_rfl
theorem deleted : checked r#"assert(Symbol !== undefined,"function");assert(Symbol.species !== undefined,"symbol");verifyProperty(Symbol,"species",{enumerable:false,configurable:true,writable:false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.SpeciesMeta.Wrong.wrong_prefix
#print axioms JsProof.Test262.SpeciesMeta.Wrong.missing_brackets
#print axioms JsProof.Test262.SpeciesMeta.Wrong.mutable
#print axioms JsProof.Test262.SpeciesMeta.Wrong.deleted

end JsProof.Test262.SpeciesMeta.Wrong

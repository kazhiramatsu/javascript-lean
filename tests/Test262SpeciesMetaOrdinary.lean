import Test262SpeciesMeta
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesMeta.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := SpeciesMeta.lexAll s | none
  let c ← SpeciesMeta.parse ts
  return SpeciesMeta.check c

theorem flags_accessor : checked r#"var prop = Object.getOwnPropertyDescriptor(RegExp.prototype, "global"); verifyProperty(prop.get, "name", { writable:false, enumerable:false, configurable:true, value:"get global" });"# = some true := by kernel_rfl
theorem map_getter : checked r#"var d = Object.getOwnPropertyDescriptor(Map, Symbol.species);verifyProperty(d.get, "name", { value:"get [Symbol.species]",enumerable:false,configurable:true,writable:false });"# = some true := by kernel_rfl
theorem nondeletable : checked r#"assert(Symbol !== undefined,"function");assert(Symbol.species !== undefined,"symbol");verifyProperty(Symbol,"species",{enumerable:false,configurable:false,writable:false});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.SpeciesMeta.Ordinary.flags_accessor
#print axioms JsProof.Test262.SpeciesMeta.Ordinary.map_getter
#print axioms JsProof.Test262.SpeciesMeta.Ordinary.nondeletable

end JsProof.Test262.SpeciesMeta.Ordinary

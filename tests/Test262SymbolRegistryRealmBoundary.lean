import Test262SymbolRegistryRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolRegistryRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_host : accepted "assert.sameValue(Symbol.for(\"x\"), Symbol.for(\"x\"));" = false := by kernel_rfl

theorem host_shadow : accepted "var Symbol = $262.createRealm().global.Symbol; assert.sameValue(Symbol.for(\"x\"),Symbol.for(\"x\"));" = false := by kernel_rfl

theorem alias_reassignment : accepted "var Foreign = $262.createRealm().global.Symbol; Foreign = Symbol; assert.sameValue(Foreign.for,Symbol.for);" = false := by kernel_rfl

theorem host_twice : accepted "var Foreign = $262.createRealm().global.Symbol; var Next = $262.createRealm().global.Symbol; assert.sameValue(Foreign.for(\"x\"),Next.for(\"x\"));" = false := by kernel_rfl

theorem unknown_global : accepted "var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Foreign.for(\"x\"),Child.for(\"x\"));" = false := by kernel_rfl

end JsProof.Test262.SymbolRegistryRealm.Boundary

#print axioms JsProof.Test262.SymbolRegistryRealm.Boundary.no_host
#print axioms JsProof.Test262.SymbolRegistryRealm.Boundary.host_shadow
#print axioms JsProof.Test262.SymbolRegistryRealm.Boundary.alias_reassignment
#print axioms JsProof.Test262.SymbolRegistryRealm.Boundary.host_twice
#print axioms JsProof.Test262.SymbolRegistryRealm.Boundary.unknown_global

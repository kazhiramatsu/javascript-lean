import Test262SymbolRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SymbolRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem dispose : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.dispose,other.dispose);" = false := by kernel_rfl

theorem async_dispose : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.asyncDispose,other.asyncDispose);" = false := by kernel_rfl

theorem wrong_name : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.unknown,other.unknown);" = false := by kernel_rfl

theorem unresolved : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other2.iterator);" = false := by kernel_rfl

theorem caller_reused : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,Symbol.iterator);" = false := by kernel_rfl

theorem wrong_owner : accepted "var other=$262.createRealm().global.Object;assert.sameValue(Symbol.iterator,other.iterator);" = false := by kernel_rfl

theorem factory_wrong : accepted "var other=$262.createRealm(0).global.Symbol;assert.sameValue(Symbol.iterator,other.iterator);" = false := by kernel_rfl

theorem duplicate : accepted "var other=$262.createRealm().global.Symbol;var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other.iterator);" = false := by kernel_rfl

theorem shadow : accepted "var Symbol=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,Symbol.iterator);" = false := by kernel_rfl

theorem trailing : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other.iterator);evil();" = false := by kernel_rfl

theorem no_query : accepted "var other=$262.createRealm().global.Symbol;" = false := by kernel_rfl

theorem missing_host : accepted "assert.sameValue(Symbol.iterator,other.iterator);" = false := by kernel_rfl

theorem wrong_metadata : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator.description,other.iterator.description);" = false := by kernel_rfl

theorem dynamic_key : accepted "var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other[key]);" = false := by kernel_rfl

end JsProof.Test262.SymbolRealm.Boundary

#print axioms JsProof.Test262.SymbolRealm.Boundary.dispose
#print axioms JsProof.Test262.SymbolRealm.Boundary.async_dispose
#print axioms JsProof.Test262.SymbolRealm.Boundary.wrong_name
#print axioms JsProof.Test262.SymbolRealm.Boundary.unresolved
#print axioms JsProof.Test262.SymbolRealm.Boundary.caller_reused
#print axioms JsProof.Test262.SymbolRealm.Boundary.wrong_owner
#print axioms JsProof.Test262.SymbolRealm.Boundary.factory_wrong
#print axioms JsProof.Test262.SymbolRealm.Boundary.duplicate
#print axioms JsProof.Test262.SymbolRealm.Boundary.shadow
#print axioms JsProof.Test262.SymbolRealm.Boundary.trailing
#print axioms JsProof.Test262.SymbolRealm.Boundary.no_query
#print axioms JsProof.Test262.SymbolRealm.Boundary.missing_host
#print axioms JsProof.Test262.SymbolRealm.Boundary.wrong_metadata
#print axioms JsProof.Test262.SymbolRealm.Boundary.dynamic_key

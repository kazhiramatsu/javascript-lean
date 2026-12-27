import Test262PrimitiveProto
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrimitiveProto.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem bad_binding : accepted "var parent=Object.getPrototypeOf(WeakRef);assert.sameValue(other,Object.prototype);" = false := by kernel_rfl

theorem shadow_local : accepted "var Object=Object.getPrototypeOf(Symbol);assert.sameValue(Object,Function.prototype);" = false := by kernel_rfl

theorem unknown_binding : accepted "assert.sameValue(Object.getPrototypeOf(X),null);" = false := by kernel_rfl

theorem unknown_parent : accepted "assert.sameValue(Object.getPrototypeOf(Map),Math.prototype);" = false := by kernel_rfl

theorem unsupported_method : accepted "assert.sameValue(Object.getPrototypeOf(Set.prototype.add),Function.prototype);" = false := by kernel_rfl

theorem primitive : accepted "assert.sameValue(Object.getPrototypeOf(1n),BigInt.prototype);" = false := by kernel_rfl

theorem bad_proto : accepted "assert.sameValue(Object.getPrototypeOf(Math.prototype),Object.prototype);" = false := by kernel_rfl

theorem nested : accepted "assert.sameValue(Object.getPrototypeOf(Object.getPrototypeOf(Set)),Object.prototype);" = false := by kernel_rfl

theorem shadow_realm : accepted "assert.sameValue(Object.getPrototypeOf(ShadowRealm),Function.prototype);" = false := by kernel_rfl

theorem disposable : accepted "assert.sameValue(Object.getPrototypeOf(DisposableStack),Function.prototype);" = false := by kernel_rfl

theorem indirect : accepted "assert.sameValue(Iterator.prototype.constructor,Iterator);" = false := by kernel_rfl

theorem typo : accepted "assert.sameValue(Map.prototype.constructors,Map);" = false := by kernel_rfl

theorem unexpected : accepted "assert.sameValue(Object.getPrototypeOf(WeakRef),Function.prototype);effect();" = false := by kernel_rfl

end JsProof.Test262.PrimitiveProto.Boundary

#print axioms JsProof.Test262.PrimitiveProto.Boundary.bad_binding
#print axioms JsProof.Test262.PrimitiveProto.Boundary.shadow_local
#print axioms JsProof.Test262.PrimitiveProto.Boundary.unknown_binding
#print axioms JsProof.Test262.PrimitiveProto.Boundary.unknown_parent
#print axioms JsProof.Test262.PrimitiveProto.Boundary.unsupported_method
#print axioms JsProof.Test262.PrimitiveProto.Boundary.primitive
#print axioms JsProof.Test262.PrimitiveProto.Boundary.bad_proto
#print axioms JsProof.Test262.PrimitiveProto.Boundary.nested
#print axioms JsProof.Test262.PrimitiveProto.Boundary.shadow_realm
#print axioms JsProof.Test262.PrimitiveProto.Boundary.disposable
#print axioms JsProof.Test262.PrimitiveProto.Boundary.indirect
#print axioms JsProof.Test262.PrimitiveProto.Boundary.typo
#print axioms JsProof.Test262.PrimitiveProto.Boundary.unexpected

import Test262PrototypeImmutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.PrototypeImmutable.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := PrototypeImmutable.lexAll s | return false
  return (PrototypeImmutable.parse ts).isSome

theorem excluded_mismatch : admitted r#"var base=Object.prototype;assert.sameValue(Reflect.setPrototypeOf(other,{__proto__:null}),false);assert(Object.isExtensible(base));"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"var base=Object.prototype;assert.sameValue(Reflect.setPrototypeOf(base,{['__proto__']:null}),false);assert(Object.isExtensible(base));"# = false := by kernel_rfl
theorem excluded_not_root : admitted r#"var base=Array.prototype;assert.sameValue(Reflect.setPrototypeOf(base,{__proto__:null}),false);assert(Object.isExtensible(base));"# = false := by kernel_rfl
theorem excluded_caller : admitted r#"var Object=Object.prototype;assert.sameValue(Reflect.setPrototypeOf(base,{__proto__:null}),false);assert(Object.isExtensible(base));"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeImmutable.Boundary.excluded_mismatch
#print axioms JsProof.Test262.PrototypeImmutable.Boundary.excluded_computed
#print axioms JsProof.Test262.PrototypeImmutable.Boundary.excluded_not_root
#print axioms JsProof.Test262.PrototypeImmutable.Boundary.excluded_caller

end JsProof.Test262.PrototypeImmutable.Boundary

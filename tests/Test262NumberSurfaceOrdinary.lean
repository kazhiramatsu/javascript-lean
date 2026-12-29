import Test262NumberSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSurface.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberSurface.lexAll s | none
  let p ← NumberSurface.parse ts
  return NumberSurface.check m helper p

theorem nonenumerable : checked .both false r#"for(var member in Number){assert.notSameValue(member,"EPSILON");}assert(!Number.propertyIsEnumerable("EPSILON"));"# = some true := by kernel_rfl
theorem arity : checked .both false r#"assert(Number.hasOwnProperty('length'));assert.sameValue(Number.length,1);"# = some true := by kernel_rfl
theorem true_number : checked .both false r#"assert.sameValue(isFinite(Math.SQRT1_2),true);"# = some true := by kernel_rfl
theorem parent : checked .both false r#"assert(Function.prototype.isPrototypeOf(Number));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.NumberSurface.Ordinary.nonenumerable
#print axioms JsProof.Test262.NumberSurface.Ordinary.arity
#print axioms JsProof.Test262.NumberSurface.Ordinary.true_number
#print axioms JsProof.Test262.NumberSurface.Ordinary.parent
end JsProof.Test262.NumberSurface.Ordinary

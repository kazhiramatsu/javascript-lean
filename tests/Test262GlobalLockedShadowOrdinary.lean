import Test262GlobalLockedShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.GlobalLockedShadow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := GlobalLockedShadow.lexAll s | none
  let c ← GlobalLockedShadow.parse ts
  return GlobalLockedShadow.check c

theorem global_slot : checked r#"Object.defineProperty(Object.prototype,'scoreCell', {value: 10, writable: false, enumerable: false, configurable: false}); var scoreCell = 12; if (!(this.hasOwnProperty('scoreCell') && scoreCell === 12)) { throw 'bad shadow'; }"# = some true := by kernel_rfl
theorem global_assert : checked r#"Object.defineProperty(Object.prototype,'sampleCount', {value: 10, writable: false, enumerable: false, configurable: false}); var sampleCount = 12; assert.sameValue(this.hasOwnProperty('sampleCount') && sampleCount === 12, true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.GlobalLockedShadow.Ordinary.global_slot
#print axioms JsProof.Test262.GlobalLockedShadow.Ordinary.global_assert

end JsProof.Test262.GlobalLockedShadow.Ordinary

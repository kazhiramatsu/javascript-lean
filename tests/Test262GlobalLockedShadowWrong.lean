import Test262GlobalLockedShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.GlobalLockedShadow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := GlobalLockedShadow.lexAll s | none
  let c ← GlobalLockedShadow.parse ts
  return GlobalLockedShadow.check c

theorem inherited : checked r#"Object.defineProperty(Object.prototype,'tallyCell', {value: 10, writable: false, enumerable: false, configurable: false}); var tallyCell = 12; assert.sameValue(this.hasOwnProperty('tallyCell') && tallyCell === 10, true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.GlobalLockedShadow.Wrong.inherited

end JsProof.Test262.GlobalLockedShadow.Wrong

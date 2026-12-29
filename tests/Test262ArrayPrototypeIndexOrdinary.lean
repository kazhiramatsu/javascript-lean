import Test262ArrayPrototypeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayPrototypeIndex.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayPrototypeIndex.lexAll s | none
  let c ← ArrayPrototypeIndex.parse ts
  return ArrayPrototypeIndex.check c

theorem shadowed : checked r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] !== 44) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } finally { delete Array.prototype[2]; }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayPrototypeIndex.Ordinary.shadowed

end JsProof.Test262.ArrayPrototypeIndex.Ordinary

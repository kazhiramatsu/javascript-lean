import Test262ArrayPrototypeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayPrototypeIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayPrototypeIndex.lexAll s | none
  let c ← ArrayPrototypeIndex.parse ts
  return ArrayPrototypeIndex.check c

theorem wrong_type : checked r#"try { Object.defineProperty(Array.prototype, '1', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '1', { configurable: false }); if (!things.hasOwnProperty('1')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('1')); } if (Array.prototype[1] !== 44) { throw new Test262Error('wrong value ' + Array.prototype[1]); } if (typeof things[1] !== 'number') { throw new Test262Error('wrong value ' + typeof things[1]); } } finally { delete Array.prototype[1]; }"# = some false := by kernel_rfl
theorem wrong_data : checked r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] !== 41) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } finally { delete Array.prototype[2]; }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayPrototypeIndex.Wrong.wrong_type
#print axioms JsProof.Test262.ArrayPrototypeIndex.Wrong.wrong_data

end JsProof.Test262.ArrayPrototypeIndex.Wrong

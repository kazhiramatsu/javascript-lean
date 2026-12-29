import Test262ArrayPrototypeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayPrototypeIndex.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayPrototypeIndex.lexAll s | return false
  return (ArrayPrototypeIndex.parse ts).isSome

theorem excluded_throw_line : admitted r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw
new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] !== 44) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } finally { delete Array.prototype[2]; }"# = false := by kernel_rfl
theorem excluded_different_index : admitted r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] !== 44) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } finally { delete Array.prototype[1]; }"# = false := by kernel_rfl
theorem excluded_split_operator : admitted r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] ! == 44) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } finally { delete Array.prototype[2]; }"# = false := by kernel_rfl
theorem excluded_no_finally : admitted r#"try { Object.defineProperty(Array.prototype, '2', { value: 44, configurable: true }); var things=[]; Object.defineProperty(things, '2', { configurable: false }); if (!things.hasOwnProperty('2')) { throw new Test262Error('wrong value ' + things.hasOwnProperty('2')); } if (Array.prototype[2] !== 44) { throw new Test262Error('wrong value ' + Array.prototype[2]); } if (typeof things[2] !== 'undefined') { throw new Test262Error('wrong value ' + typeof things[2]); } } "# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayPrototypeIndex.Boundary.excluded_throw_line
#print axioms JsProof.Test262.ArrayPrototypeIndex.Boundary.excluded_different_index
#print axioms JsProof.Test262.ArrayPrototypeIndex.Boundary.excluded_split_operator
#print axioms JsProof.Test262.ArrayPrototypeIndex.Boundary.excluded_no_finally

end JsProof.Test262.ArrayPrototypeIndex.Boundary

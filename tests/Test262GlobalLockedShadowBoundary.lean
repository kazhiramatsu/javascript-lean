import Test262GlobalLockedShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.GlobalLockedShadow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := GlobalLockedShadow.lexAll s | return false
  return (GlobalLockedShadow.parse ts).isSome

theorem excluded_wrong_name : admitted r#"Object.defineProperty(Object.prototype,'scoreCell', {value: 10, writable: false, enumerable: false, configurable: false}); var second = 12; if (!(this.hasOwnProperty('scoreCell') && scoreCell === 12)) { throw 'bad shadow'; }"# = false := by kernel_rfl
theorem excluded_reserved_name : admitted r#"Object.defineProperty(Object.prototype,'Object', {value: 10, writable: false, enumerable: false, configurable: false}); var Object = 12; if (!(this.hasOwnProperty('Object') && Object === 12)) { throw 'bad shadow'; }"# = false := by kernel_rfl
theorem excluded_throw_line : admitted r#"Object.defineProperty(Object.prototype,'scoreCell', {value: 10, writable: false, enumerable: false, configurable: false}); var scoreCell = 12; if (!(this.hasOwnProperty('scoreCell') && scoreCell === 12)) { throw
'bad shadow'; }"# = false := by kernel_rfl
theorem excluded_prototype_name : admitted r#"Object.defineProperty(Object.prototype,'toString', {value: 10, writable: false, enumerable: false, configurable: false}); var toString = 12; if (!(this.hasOwnProperty('toString') && toString === 12)) { throw 'bad shadow'; }"# = false := by kernel_rfl

#print axioms JsProof.Test262.GlobalLockedShadow.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.GlobalLockedShadow.Boundary.excluded_reserved_name
#print axioms JsProof.Test262.GlobalLockedShadow.Boundary.excluded_throw_line
#print axioms JsProof.Test262.GlobalLockedShadow.Boundary.excluded_prototype_name

end JsProof.Test262.GlobalLockedShadow.Boundary

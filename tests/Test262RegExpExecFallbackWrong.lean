import Test262RegExpExecFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecFallback.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecFallback.lexAll s | none
  let c ← RegExpExecFallback.parse ts
  return RegExpExecFallback.check c

theorem error_kind : checked r#"for (var exec of [false]) { var regex = /b/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'b'); assert.throws(RangeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'y')); }"# = some false := by kernel_rfl
theorem mismatch : checked r#"for (var exec of [null]) { var regex = /b/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, ''); assert.throws(RangeError, () => RegExp.prototype[Symbol.match].call({ exec }, '')); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecFallback.Wrong.error_kind
#print axioms JsProof.Test262.RegExpExecFallback.Wrong.mismatch

end JsProof.Test262.RegExpExecFallback.Wrong

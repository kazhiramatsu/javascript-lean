import Test262RegExpExecFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecFallback.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecFallback.lexAll s | none
  let c ← RegExpExecFallback.parse ts
  return RegExpExecFallback.check c

theorem matched : checked r#"for (var exec of [null]) { var regex = /a/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = some true := by kernel_rfl
theorem noncallable_object : checked r#"for (var exec of [{}]) { var regex = /a/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'x'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = some true := by kernel_rfl
theorem symbol : checked r#"for (var exec of [Symbol.iterator]) { var regex = /z/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'z'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecFallback.Ordinary.matched
#print axioms JsProof.Test262.RegExpExecFallback.Ordinary.noncallable_object
#print axioms JsProof.Test262.RegExpExecFallback.Ordinary.symbol

end JsProof.Test262.RegExpExecFallback.Ordinary

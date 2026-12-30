import Test262RegExpExecFallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecFallback.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpExecFallback.lexAll s | return false
  return (RegExpExecFallback.parse ts).isSome

theorem excluded_binding : admitted r#"for (var exec of [null]) { var regex = /a/; regex.exec = other; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"for (var exec of [1]) { var exec = /a/; exec.exec = exec; RegExp.prototype[Symbol.match].call(exec, 'x'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl
theorem excluded_shorthand : admitted r#"for (var exec of [null]) { var regex = /a/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ other }, 'x')); }"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"for (var exec of [1]) { var Symbol = /a/; Symbol.exec = exec; RegExp.prototype[Symbol.match].call(Symbol, 'x'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"for (var exec of [null]) { var regex = /a/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, ()
=> RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl
theorem excluded_global_re : admitted r#"for (var exec of [null]) { var regex = /a/g; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"for (var exec of [,null]) { var regex = /a/; regex.exec = exec; RegExp.prototype[Symbol.match].call(regex, 'aa'); assert.throws(TypeError, () => RegExp.prototype[Symbol.match].call({ exec }, 'x')); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_shorthand
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_arrow
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_global_re
#print axioms JsProof.Test262.RegExpExecFallback.Boundary.excluded_hole

end JsProof.Test262.RegExpExecFallback.Boundary

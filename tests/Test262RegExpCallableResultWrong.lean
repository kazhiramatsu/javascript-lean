import Test262RegExpCallableResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCallableResult.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCallableResult.lexAll s | none
  let c ← RegExpCallableResult.parse ts
  return RegExpCallableResult.check c

theorem expected_miss : checked r#"var instance = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(instance, 'a'), false);"# = some false := by kernel_rfl
theorem wrong_boolean : checked r#"var first = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(first, 'z'), false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCallableResult.Wrong.expected_miss
#print axioms JsProof.Test262.RegExpCallableResult.Wrong.wrong_boolean

end JsProof.Test262.RegExpCallableResult.Wrong

import Test262RegExpCallableResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCallableResult.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCallableResult.lexAll s | return false
  return (RegExpCallableResult.parse ts).isSome

theorem excluded_separated : admitted r#"var matcher = { exec() { return
function () {}; } }; assert.sameValue(RegExp.prototype.test.call(matcher, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_stale : admitted r#"var matcher = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(other, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_object : admitted r#"var matcher = { exec() { return {}; } }; assert.sameValue(RegExp.prototype.test.call(matcher, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var RegExp = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(RegExp, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var matcher = { get exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(matcher, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_ordinary : admitted r#"var matcher = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.exec.call(matcher, 'alpha'), true);"# = false := by kernel_rfl
theorem excluded_bad_token : admitted r#"var matcher = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(matcher, 'alpha'), 1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_separated
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_stale
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_object
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_ordinary
#print axioms JsProof.Test262.RegExpCallableResult.Boundary.excluded_bad_token

end JsProof.Test262.RegExpCallableResult.Boundary

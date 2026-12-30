import Test262RegExpCallableResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCallableResult.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCallableResult.lexAll s | none
  let c ← RegExpCallableResult.parse ts
  return RegExpCallableResult.check c

theorem direct : checked r#"var matcher = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(matcher, 'alpha'), true);"# = some true := by kernel_rfl
theorem other_name : checked r#"var searcher = { exec() { return function () {}; } }; assert.sameValue(RegExp.prototype.test.call(searcher, 'あ'), true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCallableResult.Ordinary.direct
#print axioms JsProof.Test262.RegExpCallableResult.Ordinary.other_name

end JsProof.Test262.RegExpCallableResult.Ordinary

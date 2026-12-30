import Test262StringLocaleEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleEval.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleEval.lexAll s | none
  let c ← StringLocaleEval.parse ts
  return StringLocaleEval.check c

theorem wrong_upper : checked r#"if (eval("\"bj\"").toLocaleUpperCase() !== "bj") { throw new Test262Error('condition'); }"# = some false := by kernel_rfl
theorem wrong_lower : checked r#"if (eval("\"BJ\"").toLocaleLowerCase() !== "BJ") { throw new Test262Error('condition'); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleEval.Wrong.wrong_upper
#print axioms JsProof.Test262.StringLocaleEval.Wrong.wrong_lower

end JsProof.Test262.StringLocaleEval.Wrong

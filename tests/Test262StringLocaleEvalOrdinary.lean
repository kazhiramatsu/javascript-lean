import Test262StringLocaleEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleEval.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleEval.lexAll s | none
  let c ← StringLocaleEval.parse ts
  return StringLocaleEval.check c

theorem ascii_low : checked r#"if (eval("\"BJ\"").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition' + eval('"BJ"').toLocaleLowerCase()); }"# = some true := by kernel_rfl
theorem ascii_up : checked r#"if (eval("\"bj\"").toLocaleUpperCase() !== "BJ") { throw new Test262Error('condition'); }"# = some true := by kernel_rfl
theorem text : checked r#"if (eval("'true'").toLocaleUpperCase() !== "TRUE") { throw new Test262Error('condition'); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleEval.Ordinary.ascii_low
#print axioms JsProof.Test262.StringLocaleEval.Ordinary.ascii_up
#print axioms JsProof.Test262.StringLocaleEval.Ordinary.text

end JsProof.Test262.StringLocaleEval.Ordinary

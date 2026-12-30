import Test262StringLocaleEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleEval.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleEval.lexAll s | return false
  return (StringLocaleEval.parse ts).isSome

theorem excluded_diagnostic : admitted r#"if (eval("\"BJ\"").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition' + eval('"bj"').toLocaleLowerCase()); }"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"if (eval("\"BJ\"").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition' + eval('"BJ"').toLocaleLowerCase()); }; x;"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"if (eval("\"BJ\"").toLowerCase() !== "bj") { throw new Test262Error('condition' + eval('"BJ"').toLowerCase()); }"# = false := by kernel_rfl
theorem excluded_locale : admitted r#"if (eval("\"BJ\"").toLocaleLowerCase('tr') !== "bj") { throw new Test262Error('condition' + eval('"BJ"').toLocaleLowerCase()); }"# = false := by kernel_rfl
theorem excluded_statement : admitted r#"if (eval("\"BJ\"; print(0)").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition'); }"# = false := by kernel_rfl
theorem excluded_name : admitted r#"if (eval("name").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition'); }"# = false := by kernel_rfl
theorem excluded_call : admitted r#"if (eval("f()").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition'); }"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"if ((0, eval)("\"BJ\"").toLocaleLowerCase() !== "bj") { throw new Test262Error('condition' + eval('"BJ"').toLocaleLowerCase()); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_diagnostic
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_tail
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_legacy
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_locale
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_statement
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_name
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_call
#print axioms JsProof.Test262.StringLocaleEval.Boundary.excluded_indirect

end JsProof.Test262.StringLocaleEval.Boundary

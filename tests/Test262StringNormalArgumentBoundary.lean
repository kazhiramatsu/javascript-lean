import Test262StringNormalArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalArgument.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringNormalArgument.lexAll s | return false
  return (StringNormalArgument.parse ts).isSome

theorem excluded_computed : admitted r#"function runN(){assert.sameValue("n\u0303".normalize("N-F-C".split("-")["join"]("")),"\u00f1");}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"function runN(){assert.sameValue("\u00f1".normalize("NFD".split(x).join("")),"n\u0303");}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_method : admitted r#"function runN(){assert.sameValue("\uFB01".normalize("NXKC".replaceAll("X","F")),"fi");}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"function runN(){assert.sameValue(value().normalize("N"+"F"+"K"+"D"),"fi");}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_arity : admitted r#"function runN(){assert.sameValue("\uFB01".normalize("NXKC".replace("X")),"fi");}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function runN(){assert.sameValue("n\u0303".normalize("N-F-C".split("-").join("")),"\u00f1");g();}if("normalize" in String.prototype){runN();}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function String(){assert.sameValue("\u00f1".normalize("NFD".split("").join("")),"n\u0303");}if("normalize" in String.prototype){String();}"# = false := by kernel_rfl
theorem excluded_other_call : admitted r#"function runN(){assert.sameValue("\uFB01".normalize("N"+"F"+"K"+"D"),"fi");}if("normalize" in String.prototype){z();}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_computed
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_injected
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_method
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_arity
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNormalArgument.Boundary.excluded_other_call

end JsProof.Test262.StringNormalArgument.Boundary

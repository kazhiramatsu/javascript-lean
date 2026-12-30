import Test262StringNormalArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalArgument.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNormalArgument.lexAll s | none
  let c ← StringNormalArgument.parse ts
  return StringNormalArgument.check c

theorem pipeline : checked r#"function runN(){assert.sameValue("n\u0303".normalize("N-F-C".split("-").join("")),"\u00f1");assert.sameValue("\uFB01".normalize("NXKC".replace("X","F")),"fi");assert.sameValue("\uFB01".normalize("N"+"F"+"K"+"D"),"fi");}if("normalize" in String.prototype){runN();}"# = some true := by kernel_rfl
theorem code_units : checked r#"function runN(){assert.sameValue("\u00f1".normalize("NFD".split("").join("")),"n\u0303");}if("normalize" in String.prototype){runN();}"# = some true := by kernel_rfl
theorem template : checked r#"function runN(){assert.sameValue("\u00f1".normalize("ND".replace("D","F$&")),"n\u0303");}if("normalize" in String.prototype){runN();}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringNormalArgument.Ordinary.pipeline
#print axioms JsProof.Test262.StringNormalArgument.Ordinary.code_units
#print axioms JsProof.Test262.StringNormalArgument.Ordinary.template

end JsProof.Test262.StringNormalArgument.Ordinary

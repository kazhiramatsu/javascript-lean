import Test262StringNormalArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNormalArgument.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNormalArgument.lexAll s | none
  let c ← StringNormalArgument.parse ts
  return StringNormalArgument.check c

theorem split_wrong : checked r#"function runN(){assert.sameValue("n\u0303".normalize("N-F-C".split("-").join("")),"n");}if("normalize" in String.prototype){runN();}"# = some false := by kernel_rfl
theorem replace_wrong : checked r#"function runN(){assert.sameValue("\uFB01".normalize("NXKC".replace("X","F")),"f");}if("normalize" in String.prototype){runN();}"# = some false := by kernel_rfl
theorem plus_wrong : checked r#"function runN(){assert.sameValue("\uFB01".normalize("N"+"F"+"K"+"D"),"i");}if("normalize" in String.prototype){runN();}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringNormalArgument.Wrong.split_wrong
#print axioms JsProof.Test262.StringNormalArgument.Wrong.replace_wrong
#print axioms JsProof.Test262.StringNormalArgument.Wrong.plus_wrong

end JsProof.Test262.StringNormalArgument.Wrong

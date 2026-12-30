import Test262StringPatternDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternDirect.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternDirect.lexAll s | none
  let c ← StringPatternDirect.parse ts
  return StringPatternDirect.check c

theorem wrong_null : checked r#"if (function(){return "xnullx";}().search(null) !== 2) {throw new Test262Error("bad");}
"# = some false := by kernel_rfl
theorem wrong_entry : checked r#"if (function(){return "xnullx";}().match(null)[0] !== "xnullx") {throw new Test262Error("bad");}
"# = some false := by kernel_rfl
theorem abstract_wrong : checked r#"if ("cab".search("ab") != 2) {throw new Test262Error("bad");}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternDirect.Wrong.wrong_null
#print axioms JsProof.Test262.StringPatternDirect.Wrong.wrong_entry
#print axioms JsProof.Test262.StringPatternDirect.Wrong.abstract_wrong

end JsProof.Test262.StringPatternDirect.Wrong

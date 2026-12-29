import Test262StringPatternTemplate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternTemplate.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternTemplate.lexAll s | none
  let c ← StringPatternTemplate.parse ts
  return StringPatternTemplate.check c

theorem wrongDigit : checked r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(rx, "$11" + 4) !== "x4") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$11" + 4))); }
"# = some false := by kernel_rfl
theorem skipGlobal : checked r#"var strVal = "x1y1z";
var rx = /1/;
if (strVal.replace(rx, "$&" + "q") !== "x1qy1qz") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$&" + "q"))); }
"# = some false := by kernel_rfl
theorem literalClaim : checked r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(rx, "$" + "2") !== "$2") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$" + "2"))); }
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternTemplate.Wrong.wrongDigit
#print axioms JsProof.Test262.StringPatternTemplate.Wrong.skipGlobal
#print axioms JsProof.Test262.StringPatternTemplate.Wrong.literalClaim

end JsProof.Test262.StringPatternTemplate.Wrong

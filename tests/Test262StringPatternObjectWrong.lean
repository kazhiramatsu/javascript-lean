import Test262StringPatternObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternObject.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternObject.lexAll s | none
  let c ← StringPatternObject.parse ts
  return StringPatternObject.check c

theorem secondClaim : checked r#"var inputObj = {toString:function(){return {};},valueOf:function(){return 7;}}
if ("a7x".match(inputObj)[0] !== "x") { throw new Test262Error("bad " + ("a7x".match(inputObj)[0])); }
"# = some false := by kernel_rfl
theorem normalClaim : checked r#"var inputObj = {toString:function(){return {};},valueOf:function(){return 7;}}
var textVal = new String("a7x");
try { var answer = textVal.match(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "fail") { throw new Test262Error("failure " + caught); } }
"# = some false := by kernel_rfl
theorem payload : checked r#"var inputObj = {toString:function(){throw "fail";},valueOf:function(){return 7;}}
var textVal = "a7x";
try { var answer = textVal.search(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "other") { throw new Test262Error("failure " + caught); } }
"# = some false := by kernel_rfl
theorem indexClaim : checked r#"var inputObj = new RegExp("x");
var textVal = "a7x";
if (textVal.search(inputObj) !== 1) { throw new Test262Error("bad " + (textVal.search(inputObj))); }
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternObject.Wrong.secondClaim
#print axioms JsProof.Test262.StringPatternObject.Wrong.normalClaim
#print axioms JsProof.Test262.StringPatternObject.Wrong.payload
#print axioms JsProof.Test262.StringPatternObject.Wrong.indexClaim

end JsProof.Test262.StringPatternObject.Wrong

import Test262StringPatternObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternObject.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternObject.lexAll s | none
  let c ← StringPatternObject.parse ts
  return StringPatternObject.check c

theorem firstValue : checked r#"var inputObj = {toString:function(){return "x";}}
var textVal = "a7x";
if (textVal.match(inputObj)[0] !== "x") { throw new Test262Error("bad " + (textVal.match(inputObj)[0])); }
var later;
"# = some true := by kernel_rfl
theorem fallbackValue : checked r#"var inputObj = {toString:function(){return {};},valueOf:function(){return 7;}}
if ("a7x".match(inputObj)[0] !== "7") { throw new Test262Error("bad " + ("a7x".match(inputObj)[0])); }
"# = some true := by kernel_rfl
theorem throwFirst : checked r#"var inputObj = {toString:function(){throw "fail";},valueOf:function(){return 7;}}
var textVal = "a7x";
try { var answer = textVal.search(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "fail") { throw new Test262Error("failure " + caught); } }
"# = some true := by kernel_rfl
theorem throwSecond : checked r#"var inputObj = {toString:function(){return {};},valueOf:function(){throw "fail";}}
var textVal = new String("a7x");
try { var answer = textVal.match(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "fail") { throw new Test262Error("failure " + caught); } }
"# = some true := by kernel_rfl
theorem constructed : checked r#"var inputObj = new RegExp("x");
if ("a7x".search(inputObj) !== 2) { throw new Test262Error("bad " + ("a7x".search(inputObj))); }
"# = some true := by kernel_rfl
theorem shortCircuit : checked r#"var inputObj = {toString:function(){return "x";},valueOf:function(){throw "fail";}};
var textVal = "a7x";
if (textVal.search(inputObj) !== 2) { throw new Test262Error("bad " + (textVal.search(inputObj))); }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternObject.Ordinary.firstValue
#print axioms JsProof.Test262.StringPatternObject.Ordinary.fallbackValue
#print axioms JsProof.Test262.StringPatternObject.Ordinary.throwFirst
#print axioms JsProof.Test262.StringPatternObject.Ordinary.throwSecond
#print axioms JsProof.Test262.StringPatternObject.Ordinary.constructed
#print axioms JsProof.Test262.StringPatternObject.Ordinary.shortCircuit

end JsProof.Test262.StringPatternObject.Ordinary

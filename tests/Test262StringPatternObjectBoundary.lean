import Test262StringPatternObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternObject.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternObject.lexAll s | return false
  return (StringPatternObject.parse ts).isSome

theorem excluded_separator : admitted r#"var inputObj = {toString:function(){return "x";}} var textVal = "a7x";
if (textVal.match(inputObj)[0] !== "x") { throw new Test262Error("bad " + (textVal.match(inputObj)[0])); }
var later;
"# = false := by kernel_rfl
theorem excluded_lineReturn : admitted r#"var inputObj = {toString:function(){return {};},valueOf:function(){return
7;}}
if ("a7x".match(inputObj)[0] !== "7") { throw new Test262Error("bad " + ("a7x".match(inputObj)[0])); }
"# = false := by kernel_rfl
theorem excluded_lineThrow : admitted r#"var inputObj = {toString:function(){return {};},valueOf:function(){throw
"fail";}}
var textVal = new String("a7x");
try { var answer = textVal.match(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "fail") { throw new Test262Error("failure " + caught); } }
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var inputObj = {toString:function(){return {};},valueOf:function(){throw "fail";}}
var textVal = new String("a7x");
try { var inputObj = textVal.match(inputObj); throw new Test262Error("missing"); } catch (caught) { if (caught !== "fail") { throw new Test262Error("failure " + caught); } }
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var inputObj = {toString:function(){throw "fail";},valueOf:function(){return 7;}}
var textVal = "a7x";
try { var answer = textVal.search(inputObj); throw new Test262Error("missing"); } catch (Test262Error) { if (Test262Error !== "fail") { throw new Test262Error("failure " + Test262Error); } }
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var inputObj = {toString:function(){return {};},toString:function(){return 7;}}
if ("a7x".match(inputObj)[0] !== "7") { throw new Test262Error("bad " + ("a7x".match(inputObj)[0])); }
"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var inputObj = {toString:function(){return "x";}}
var textVal = "a7x";
if (textVal.match(textVal)[0] !== "x") { throw new Test262Error("bad " + (textVal.match(inputObj)[0])); }
var later;
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var inputObj = {toString:function(){return "x";}}
var textVal = "a7x";
if (textVal.match(inputObj)[0] !== "x") { throw new Test262Error("bad " + (textVal.match(inputObj)[0])); }
var later;
inputObj.toString();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_separator
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_lineReturn
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_lineThrow
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_alias
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_unrelated
#print axioms JsProof.Test262.StringPatternObject.Boundary.excluded_trailing

end JsProof.Test262.StringPatternObject.Boundary

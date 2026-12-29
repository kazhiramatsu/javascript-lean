import Test262StringPatternTemplate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternTemplate.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternTemplate.lexAll s | return false
  return (StringPatternTemplate.parse ts).isSome

theorem excluded_alias : admitted r#"var rx = "x7";
var rx = /(x)(7)/;
if (rx.replace(rx, "$11" + 4) !== "x14") { throw new Test262Error('bad: \'template\' ' + (rx.replace(rx, "$11" + 4))); }
"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(other, "$11" + 4) !== "x14") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$11" + 4))); }
"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"var strVal = "x1y1z";
var rx = /1/gg;
if (strVal.replace(rx, "$&" + "q") !== "x1qy1qz") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$&" + "q"))); }
"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(rx, "$11" + foo()) !== "x14") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$11" + 4))); }
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var rx = new RegExp("1");
if ("x1y1z".replace(rx, 9) !== "x9y1z") { throw
new Test262Error('bad: \'template\' ' + ("x1y1z".replace(rx, 9))); }
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var strVal = "x1y1z";
var rx = /1/g;
if (strVal.replace(rx, "$&" + "q") !== "x1qy1qz") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$&" + "q"))); }
rx.lastIndex=100;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_alias
#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_outside
#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_dup
#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_unsafe
#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringPatternTemplate.Boundary.excluded_trailing

end JsProof.Test262.StringPatternTemplate.Boundary

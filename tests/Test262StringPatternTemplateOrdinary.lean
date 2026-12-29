import Test262StringPatternTemplate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternTemplate.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternTemplate.lexAll s | none
  let c ← StringPatternTemplate.parse ts
  return StringPatternTemplate.check c

theorem leftPart : checked r#"var strVal = "x1y1z";
var rx = /1/g;
if (strVal.replace(rx, "$`" + "_") !== "xx_yx1y_z") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$`" + "_"))); }
"# = some true := by kernel_rfl
theorem rightPart : checked r#"var strVal = "x1y1z";
var rx = /1/g;
if (strVal.replace(rx, "$'" + "?") !== "xy1z?yz?z") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$'" + "?"))); }
"# = some true := by kernel_rfl
theorem eleven : checked r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(rx, "$11" + 4) !== "x14") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$11" + 4))); }
"# = some true := by kernel_rfl
theorem dollar : checked r#"var strVal = "x1y1z";
var rx = /1/g;
if (strVal.replace(rx, "$$" + "2") !== "x$2y$2z") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$$" + "2"))); }
"# = some true := by kernel_rfl
theorem whole : checked r#"var strVal = "x1y1z";
var rx = /1/g;
if (strVal.replace(rx, "$&" + "q") !== "x1qy1qz") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$&" + "q"))); }
"# = some true := by kernel_rfl
theorem composed : checked r#"var strVal = "x7";
var rx = /(x)(7)/;
if (strVal.replace(rx, "$" + "2") !== "7") { throw new Test262Error('bad: \'template\' ' + (strVal.replace(rx, "$" + "2"))); }
"# = some true := by kernel_rfl
theorem constructorCase : checked r#"var rx = new RegExp("1");
if ("x1y1z".replace(rx, 9) !== "x9y1z") { throw new Test262Error('bad: \'template\' ' + ("x1y1z".replace(rx, 9))); }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.leftPart
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.rightPart
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.eleven
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.dollar
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.whole
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.composed
#print axioms JsProof.Test262.StringPatternTemplate.Ordinary.constructorCase

end JsProof.Test262.StringPatternTemplate.Ordinary

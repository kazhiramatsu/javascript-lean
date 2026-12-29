import Test262StringPatternPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternPair.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternPair.lexAll s | none
  let c ← StringPatternPair.parse ts
  return StringPatternPair.check c

theorem bad_index : checked r#"var actual = "aba".match("a");
var other = RegExp("b").exec("aba");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some false := by kernel_rfl
theorem bad_input : checked r#"var actual = "ab".match("a");
var other = RegExp("a").exec("ac");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some false := by kernel_rfl
theorem bad_item : checked r#"var actual = "abc".match("a");
var other = RegExp("ab").exec("abc");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternPair.Wrong.bad_index
#print axioms JsProof.Test262.StringPatternPair.Wrong.bad_input
#print axioms JsProof.Test262.StringPatternPair.Wrong.bad_item

end JsProof.Test262.StringPatternPair.Wrong

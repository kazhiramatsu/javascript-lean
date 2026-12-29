import Test262StringPatternPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternPair.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternPair.lexAll s | return false
  return (StringPatternPair.parse ts).isSome

theorem excluded_shadow : admitted r#"var actual = "cup".match();
var String = RegExp(undefined).exec("cup");
if (actual.length !== String.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== String.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== String.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < String.length; k++) { if (actual[k] !== String[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; actual++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_undeclared : admitted r#"var actual = "cup".match(z);
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_postfix_break : admitted r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k
++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_wrong_guard : admitted r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k > other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_not_equal : admitted r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length === other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
read();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_alias
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_undeclared
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_postfix_break
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_wrong_guard
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_not_equal
#print axioms JsProof.Test262.StringPatternPair.Boundary.excluded_unrelated

end JsProof.Test262.StringPatternPair.Boundary

import Test262StringPatternPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternPair.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternPair.lexAll s | none
  let c ← StringPatternPair.parse ts
  return StringPatternPair.check c

theorem undefined_arg : checked r#"var actual = "cup".match();
var other = RegExp(undefined).exec("cup");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some true := by kernel_rfl
theorem var_decl : checked r#"var actual = new String("cab").match(tag);
var other = RegExp(tag).exec("cab");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
var tag;
"# = some true := by kernel_rfl
theorem primitive_hint : checked r#"var seed = {valueOf:function(){},toString:void 0};
var actual = new String(seed).match(function(){}());
var other = RegExp(void 0).exec("undefined");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some true := by kernel_rfl
theorem plain_pattern : checked r#"var actual = String("cab").match("ab");
var other = RegExp("ab").exec("cab");
if (actual.length !== other.length) {throw new Test262Error("bad length" + actual.length);}
if (actual.index !== other.index) {throw new Test262Error("bad index" + actual.index);}
if (actual.input !== other.input) {throw new Test262Error("bad input" + actual.input);}
for (var k=0; k < other.length; k++) { if (actual[k] !== other[k]) {throw new Test262Error("slot " + k + ": " + actual[k]);} }
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternPair.Ordinary.undefined_arg
#print axioms JsProof.Test262.StringPatternPair.Ordinary.var_decl
#print axioms JsProof.Test262.StringPatternPair.Ordinary.primitive_hint
#print axioms JsProof.Test262.StringPatternPair.Ordinary.plain_pattern

end JsProof.Test262.StringPatternPair.Ordinary

import Test262RegExpNest
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNest.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem deep_capture : checked r#"var txt = "aB3";
var op = "(";
var endMark = ")";
var src = "";
var depth = 2;
for (var k=0; k<depth; k++) src += op;
src += txt;
for (k=0; k<depth; k++) src += endMark;
var rx = new RegExp(src);
var got = rx.exec(txt);
var target = [];
for (var k=0; k<=depth; k++) target.push(txt);
target.index = 0;
target.input = txt;
assert.sameValue(got.length, target.length, "size");
assert.sameValue(got.index, target.index);
assert.sameValue(got.input, target.input);
for (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], "row"); }"# = some true := by kernel_rfl

theorem deep_passive : checked r#"var txt = "aB3";
var op = "(?:";
var endMark = ")";
var src = "";
var depth = 3;
for (var k=0; k<depth; k++) src += op;
src += txt;
for (k=0; k<depth; k++) src += endMark;
var rx = new RegExp(src);
var got = rx.exec(txt);
var target = [txt];
target.index = 0;
target.input = txt;
assert.sameValue(got.length, target.length, "size");
assert.sameValue(got.index, target.index);
assert.sameValue(got.input, target.input);
for (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], "row"); }"# = some true := by kernel_rfl

theorem deep_empty : checked r#"var txt = "";
var op = "(";
var endMark = ")";
var src = "";
var depth = 1;
for (var k=0; k<depth; k++) src += op;
src += txt;
for (k=0; k<depth; k++) src += endMark;
var rx = new RegExp(src);
var got = rx.exec(txt);
var target = [];
for (var k=0; k<=depth; k++) target.push(txt);
target.index = 0;
target.input = txt;
assert.sameValue(got.length, target.length, "size");
assert.sameValue(got.index, target.index);
assert.sameValue(got.input, target.input);
for (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], "row"); }"# = some true := by kernel_rfl

theorem deep_flat : checked r#"var txt = "aB3";
var op = "(?:";
var endMark = ")";
var src = "";
var depth = 0;
for (var k=0; k<depth; k++) src += op;
src += txt;
for (k=0; k<depth; k++) src += endMark;
var rx = new RegExp(src);
var got = rx.exec(txt);
var target = [];
for (var k=0; k<=depth; k++) target.push(txt);
target.index = 0;
target.input = txt;
assert.sameValue(got.length, target.length, "size");
assert.sameValue(got.index, target.index);
assert.sameValue(got.input, target.input);
for (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], "row"); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNest.Controls

#print axioms JsProof.Test262.RegExpNest.Controls.deep_capture
#print axioms JsProof.Test262.RegExpNest.Controls.deep_passive
#print axioms JsProof.Test262.RegExpNest.Controls.deep_empty
#print axioms JsProof.Test262.RegExpNest.Controls.deep_flat

import Test262RegExpSpaceLoop
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSpaceLoop.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fail_first : checked r#"var k; var pad; var raw; var got;
var ws = [9,10];
for (k=0; k<11; k++) {
  if (k === 2) {continue;}
  if (k === 4) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"Y","missing "+k);
  }
}"# = some false := by kernel_rfl

theorem fail_omission : checked r#"var k; var pad; var raw; var got;
var ws = [9];
for (k=0; k<11; k++) {
  if (k === 2) {continue;}
  if (k === 4) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"X","missing "+k);
  }
}"# = some false := by kernel_rfl

theorem fail_extra : checked r#"var k; var pad; var raw; var got;
var ws = [3,9,10];
for (k=0; k<11; k++) {
  if (k === 2) {continue;}
  if (k === 4) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"X","missing "+k);
  }
}"# = some false := by kernel_rfl

theorem fail_skip : checked r#"var k; var pad; var raw; var got;
var ws = [];
for (k=0; k<11; k++) {
  if (k === 9) {continue;}
  if (k === 8) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"X","missing "+k);
  }
}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSpaceLoop.Controls

#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.fail_first
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.fail_omission
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.fail_extra
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.fail_skip

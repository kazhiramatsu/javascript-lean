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

theorem skip_both : checked r#"var k; var pad; var raw; var got;
var ws = [];
for (k=0; k<11; k++) {
  if (k === 9) {continue;}
  if (k === 10) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"X","missing "+k);
  }
}"# = some true := by kernel_rfl

theorem skip_duplicate : checked r#"var k; var pad; var raw; var got;
var ws = [10];
for (k=0; k<11; k++) {
  if (k === 9) {continue;}
  if (k === 9) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"X");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"X","missing "+k);
  }
}"# = some true := by kernel_rfl

theorem skip_equal : checked r#"var k; var pad; var raw; var got;
var ws = [1];
for (k=0; k<2; k++) {
  if (k === 2) {continue;}
  if (k === 3) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"\u0001");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"\u0001","missing "+k);
  }
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSpaceLoop.Controls

#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.skip_both
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.skip_duplicate
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.skip_equal

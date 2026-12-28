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

theorem range_small : checked r#"var k; var pad; var raw; var got;
var ws = [9,10,];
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
}"# = some true := by kernel_rfl

theorem range_hex : checked r#"var k; var pad; var raw; var got;
var ws = [0x0D,0x09,0x0A,11,12,13];
for (k=0; k<0x0E; k++) {
  if (k === 0x1) {continue;}
  if (k === 0x11) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"zz");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"zz","missing "+k);
  }
}"# = some true := by kernel_rfl

theorem range_empty : checked r#"var k; var pad; var raw; var got;
var ws = [];
for (k=0; k<0; k++) {
  if (k === 1) {continue;}
  if (k === 2) {continue;}
  raw=String.fromCharCode(k);
  got=raw.replace(/\S+/g,"x");
  if (ws.indexOf(k) >= 0) {
    assert.sameValue(got,raw,"present "+k);
  } else {
    assert.sameValue(got,"y","missing "+k);
  }
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSpaceLoop.Controls

#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.range_small
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.range_hex
#print axioms JsProof.Test262.RegExpSpaceLoop.Controls.range_empty

import Test262RegExpPassage
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPassage.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem pieces_cross : checked r#"var src = "a" +
   "b" +
   "a" +
   "b"
var EXPECTED=2;
var pat=/ab/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem pieces_spanning : checked r#"var src = "z" +
   "ab" +
   "" +
   "c" +
   "dq" +
   "ab" +
   "cd";
var EXPECTED=2;
var pat=/abcd/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem pieces_empty : checked r#"var src = ""
var EXPECTED=0;
var pat=/b/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem pieces_escape : checked r#"var src = "a\n" +
   "b" +
   "a\t" +
   "c"
var EXPECTED=2;
var pat=/a\s{1,}(b|c)/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem pieces_capture : checked r#"var src = "pa" +
   "x" +
   "p" +
   "x" +
   "pabx"
var EXPECTED=2;
var pat=/(pa?|pb)x/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem pieces_asi : checked r#"var src = "ab" +
   "aba"

var EXPECTED=3;
var pat=/a/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPassage.Controls

#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_cross
#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_spanning
#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_empty
#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_escape
#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_capture
#print axioms JsProof.Test262.RegExpPassage.Controls.pieces_asi

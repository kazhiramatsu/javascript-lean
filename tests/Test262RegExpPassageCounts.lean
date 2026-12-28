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

theorem counts_overlap : checked r#"var src = "aa" +
   "a"
var EXPECTED=2;
var pat=/aa/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some false := by kernel_rfl

theorem counts_early : checked r#"var src = "a" +
   "a" +
   "b"
var EXPECTED=0;
var pat=/ab/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some false := by kernel_rfl

theorem counts_carry : checked r#"var src = "ab" +
   "c" +
   "a" +
   "bc"
var EXPECTED=1;
var pat=/abc/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some false := by kernel_rfl

theorem counts_skip : checked r#"var src = "xx" +
   "y" +
   "yxy" +
   "xy"
var EXPECTED=3;
var pat=/xy/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

theorem counts_greedy : checked r#"var src = "ab" +
   "b" +
   "b" +
   "b"
var EXPECTED=4;
var pat=/ab+/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some false := by kernel_rfl

theorem counts_alternation : checked r#"var src = "a" +
   "a" +
   "a" +
   "a"
var EXPECTED=2;
var pat=/aa|a/g;
var count=0;
do { var item = pat.exec(src); if (item !== null) { count++; } else { break; } } while (1);
assert.sameValue(count,EXPECTED,"total");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPassage.Controls

#print axioms JsProof.Test262.RegExpPassage.Controls.counts_overlap
#print axioms JsProof.Test262.RegExpPassage.Controls.counts_early
#print axioms JsProof.Test262.RegExpPassage.Controls.counts_carry
#print axioms JsProof.Test262.RegExpPassage.Controls.counts_skip
#print axioms JsProof.Test262.RegExpPassage.Controls.counts_greedy
#print axioms JsProof.Test262.RegExpPassage.Controls.counts_alternation

import Test262RegExpCell
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCell.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flow_interleave : checked r#"assert(/💚{2}/u.test("💚💚"));
var face=/[😀-😂]/ug;
assert(face.test("😁"));
assert.sameValue(/^[^😀]$/u.exec("😀"),null);
assert.sameValue(face.lastIndex,2);"# = some true := by kernel_rfl

theorem flow_multiline : checked r#"var current; current=/^b/y; current.lastIndex=1;
assert.sameValue(current.test("\nb"),false);
assert.sameValue(current.lastIndex,0);
current=/^b/my; current.lastIndex=1;
assert(current.test("\nb"));
assert.sameValue(current.lastIndex,2);"# = some true := by kernel_rfl

theorem flow_negated : checked r#"assert.sameValue(/[^❤️]/u.exec("❤️"),null);"# = some true := by kernel_rfl

theorem flow_miss : checked r#"var check=/z/g; check.lastIndex=2;assert.sameValue(check.exec("z"),null);assert.sameValue(check.lastIndex,0);"# = some true := by kernel_rfl

theorem flow_range : checked r#"var mask=/[💩-💫]/u;assert.sameValue(mask.test("💨"),false);assert(mask.test("💫"));assert.sameValue(mask.test("💬"),false);"# = some true := by kernel_rfl

theorem flow_reset : checked r#"var a=/a/y;a.lastIndex=3;a=/a/y;assert.sameValue(a.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCell.Controls

#print axioms JsProof.Test262.RegExpCell.Controls.flow_interleave
#print axioms JsProof.Test262.RegExpCell.Controls.flow_multiline
#print axioms JsProof.Test262.RegExpCell.Controls.flow_negated
#print axioms JsProof.Test262.RegExpCell.Controls.flow_miss
#print axioms JsProof.Test262.RegExpCell.Controls.flow_range
#print axioms JsProof.Test262.RegExpCell.Controls.flow_reset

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

theorem wrong_sticky : checked r#"var rx=/^b/y;rx.lastIndex=1;assert(rx.test("\nb"));"# = some false := by kernel_rfl

theorem wrong_mode : checked r#"var rx=/^b/my;rx.lastIndex=1;assert.sameValue(rx.test("\nb"),false);"# = some false := by kernel_rfl

theorem wrong_offset : checked r#"var rx=/^.$/ug;assert(rx.test("😀"));assert.sameValue(rx.lastIndex,1);"# = some false := by kernel_rfl

theorem wrong_negated : checked r#"assert.sameValue(/[^🐈]/u.exec("🐕"),null);"# = some false := by kernel_rfl

theorem wrong_result : checked r#"var rx=/^a/; assert.sameValue(rx.exec("a"),null);"# = some false := by kernel_rfl

theorem wrong_reuse : checked r#"var rx=/a/g;rx.lastIndex=2;rx=/b/g;assert.sameValue(rx.lastIndex,2);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCell.Controls

#print axioms JsProof.Test262.RegExpCell.Controls.wrong_sticky
#print axioms JsProof.Test262.RegExpCell.Controls.wrong_mode
#print axioms JsProof.Test262.RegExpCell.Controls.wrong_offset
#print axioms JsProof.Test262.RegExpCell.Controls.wrong_negated
#print axioms JsProof.Test262.RegExpCell.Controls.wrong_result
#print axioms JsProof.Test262.RegExpCell.Controls.wrong_reuse

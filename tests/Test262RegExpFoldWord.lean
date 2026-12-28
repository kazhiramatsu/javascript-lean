import Test262RegExpFold
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFold.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem word_legacy : checked r#"var p=/(?i:\w)/;assert(!p.test("\u017f"));assert(!p.test("\u212a"));assert(p.test("_"));"# = some true := by kernel_rfl

theorem word_added : checked r#"var p=/(?i-:\b\w)/u;assert(p.test("\u017f"));assert(p.test("\u212a"));assert(!p.test("-"));"# = some true := by kernel_rfl

theorem word_removed : checked r#"var p=/(?-i:\W)/ui;assert(p.test("\u017f"));assert(p.test("\u212a"));assert(!p.test("_"));"# = some true := by kernel_rfl

theorem word_interior : checked r#"var p=/(?i:Z\B)/u;assert(p.test("Z\u017f"));assert(!p.test("Z "));assert(p.test("z\u212a"));"# = some true := by kernel_rfl

theorem word_cursor : checked r#"var p=/(?i:\w)/uy;assert(p.test("\u017f"));assert(!p.test("\u017f"));assert(p.test("\u212a"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFold.Controls

#print axioms JsProof.Test262.RegExpFold.Controls.word_legacy
#print axioms JsProof.Test262.RegExpFold.Controls.word_added
#print axioms JsProof.Test262.RegExpFold.Controls.word_removed
#print axioms JsProof.Test262.RegExpFold.Controls.word_interior
#print axioms JsProof.Test262.RegExpFold.Controls.word_cursor

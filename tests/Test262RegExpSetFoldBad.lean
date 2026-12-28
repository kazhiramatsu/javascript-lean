import Test262RegExpSetFold
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSetFold.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_early : checked r#"assert.sameValue(/\P{ASCII}/iv.test("ſ"),true);"# = some false := by kernel_rfl

theorem bad_invert : checked r#"assert.sameValue(/[^\q{K}]/iv.test("k"),true);"# = some false := by kernel_rfl

theorem bad_ungrouped : checked r#"assert.sameValue(/^[\q{sk}]$/iv.test("Xsk"),true);"# = some false := by kernel_rfl

theorem bad_inner : checked r#"assert(/[\q{SS}&&\q{ſA}]/iv.test("ſA"));"# = some false := by kernel_rfl

theorem bad_missing_i : checked r#"assert(/[\p{gc=Lu}&&k]/v.test("k"));"# = some false := by kernel_rfl

theorem bad_missing_v : checked r#"assert.sameValue(/[\p{Any}--\q{K}]/v.test("k"),false);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSetFold.Controls

#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_early
#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_invert
#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_ungrouped
#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_inner
#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_missing_i
#print axioms JsProof.Test262.RegExpSetFold.Controls.bad_missing_v

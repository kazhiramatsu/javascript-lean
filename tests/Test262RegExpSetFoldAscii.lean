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

theorem ascii_omission : checked r#"assert.sameValue(/\P{ASCII}/iv.test("K"),false);"# = some true := by kernel_rfl

theorem ascii_upper : checked r#"assert.sameValue(/[\p{gc=Lu}&&a]/iv.test("A"),true);"# = some true := by kernel_rfl

theorem ascii_extra : checked r#"assert.sameValue(/[^\p{ASCII}]/vi.test("AÉ"),true);"# = some true := by kernel_rfl

theorem ascii_folded : checked r#"assert.sameValue(/[\p{ASCII}&&\q{K}]/iv.test("K"),true);"# = some true := by kernel_rfl

theorem ascii_distinct : checked r#"assert.sameValue(/\p{ASCII}/v.test("ſ"),false);"# = some true := by kernel_rfl

theorem ascii_subtract : checked r#"assert.sameValue(/[\p{Any}--\p{ASCII}]/iv.test("é"),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSetFold.Controls

#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_omission
#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_upper
#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_extra
#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_folded
#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_distinct
#print axioms JsProof.Test262.RegExpSetFold.Controls.ascii_subtract

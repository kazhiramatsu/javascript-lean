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

theorem quoted_equal : checked r#"assert.sameValue(/^[\q{SK}--\q{ſK}]$/vi.test("ſk"),false);"# = some true := by kernel_rfl

theorem quoted_different : checked r#"assert(/^[\q{sk}--\q{ſK}]$/v.test("sk"));"# = some true := by kernel_rfl

theorem quoted_union : checked r#"assert(/[\q{SS}\q{éK}]/iv.test("?ÉK"),"word");"# = some true := by kernel_rfl

theorem quoted_upper : checked r#"assert(/[\p{gc=Lu}&&\q{é}]/iv.test("é"));"# = some true := by kernel_rfl

theorem quoted_intersection : checked r#"assert(/^[\q{SK}&&\q{ſK}]$/iv.test("sK"));"# = some true := by kernel_rfl

theorem quoted_suffix : checked r#"assert.sameValue(/^[\q{abc}]$/vi.test("abc!"),false);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSetFold.Controls

#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_equal
#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_different
#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_union
#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_upper
#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_intersection
#print axioms JsProof.Test262.RegExpSetFold.Controls.quoted_suffix

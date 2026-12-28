import Test262RegExpLegacyMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem range_control : checked r#"assert(/[\c_]/.test("\x1f")); assert(!/\c_/.test("\x1f"));"# = some true := by kernel_rfl

theorem range_union : checked r#"var hit; hit = /[c-\d]+/.exec("3-cz"); assert.sameValue(hit[0], "3-c");"# = some true := by kernel_rfl

theorem range_other : checked r#"var flag = /[^\w-%]/.test("-"); assert.sameValue(flag, false);"# = some true := by kernel_rfl

theorem range_quantified : checked r#"assert.sameValue(/.(?!x){2}/.exec("cx")[0], "x");"# = some true := by kernel_rfl

theorem range_text : checked r#"assert(/p{at}]q/.test("p{at}]q"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyMatch.Controls

#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.range_control
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.range_union
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.range_other
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.range_quantified
#print axioms JsProof.Test262.RegExpLegacyMatch.Controls.range_text

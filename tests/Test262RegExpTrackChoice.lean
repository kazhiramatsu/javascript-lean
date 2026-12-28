import Test262RegExpTrack
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTrack.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem choice_first : checked r#"assert(/(?<tag>r)|(?<tag>s)/.test("rs"));"# = some true := by kernel_rfl

theorem choice_second : checked r#"assert(/(?:(?<a>u)|(?<a>v))\k<a>/.test("zvv"));"# = some true := by kernel_rfl

theorem choice_retry : checked r#"assert(/(?:(?<m>u)|(?<m>uv))\k<m>z/.test("uvuvz"));"# = some true := by kernel_rfl

theorem choice_forward : checked r#"assert(/\k<n>(?:(?<n>j)|(?<n>k))/.test("j"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTrack.Controls

#print axioms JsProof.Test262.RegExpTrack.Controls.choice_first
#print axioms JsProof.Test262.RegExpTrack.Controls.choice_second
#print axioms JsProof.Test262.RegExpTrack.Controls.choice_retry
#print axioms JsProof.Test262.RegExpTrack.Controls.choice_forward

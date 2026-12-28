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

theorem bad_stale : checked r#"let localResult = /(?:(?:(?<x>a)|(?<x>b)|c)\k<x>){2}/.test("bbc"); assert.sameValue(localResult, false);"# = some false := by kernel_rfl

theorem bad_missing : checked r#"assert(/(?:(?<x>a)|(?<x>b))\k<x>/.test("ba"));"# = some false := by kernel_rfl

theorem bad_repeat : checked r#"assert(/(?:(?:(?<x>a)|(?<x>b))\k<x>){2}/.test("aaba"));"# = some false := by kernel_rfl

theorem bad_suffix : checked r#"assert.sameValue(/(?:(?<u>u)|(?<u>v))\k<u>/.test("wuu"), false);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTrack.Controls

#print axioms JsProof.Test262.RegExpTrack.Controls.bad_stale
#print axioms JsProof.Test262.RegExpTrack.Controls.bad_missing
#print axioms JsProof.Test262.RegExpTrack.Controls.bad_repeat
#print axioms JsProof.Test262.RegExpTrack.Controls.bad_suffix

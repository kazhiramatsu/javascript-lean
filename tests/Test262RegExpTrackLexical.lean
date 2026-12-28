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

theorem lexical_two : checked r#"let one = /(?<a>g)|(?<a>h)/.test("h"); assert(one);
let two = /(?:(?<a>g)|(?<a>h))\k<a>/.test("gh"); assert.sameValue(two, false);"# = some true := by kernel_rfl

theorem lexical_escaped : checked r#"assert(/(?:(?<\u0061>k)|(?<a>m))\k<a>/.test("mm"));"# = some true := by kernel_rfl

theorem lexical_unmatched : checked r#"assert.sameValue(/(?:(?<x>p)|(?<x>q))\k<x>/.test("qp"),false);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTrack.Controls

#print axioms JsProof.Test262.RegExpTrack.Controls.lexical_two
#print axioms JsProof.Test262.RegExpTrack.Controls.lexical_escaped
#print axioms JsProof.Test262.RegExpTrack.Controls.lexical_unmatched

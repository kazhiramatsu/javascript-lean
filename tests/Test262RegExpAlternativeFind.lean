import Test262RegExpAlternative
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpAlternative.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem find_first : checked r#"assert.sameValue("aqp".search(/(?<key>p)|(?<key>q)/),1);"# = some true := by kernel_rfl

theorem find_global : checked r#"assert.sameValue("p".search(/(?<key>p)|(?<key>q)/g),0);"# = some true := by kernel_rfl

theorem find_absent : checked r#"assert.sameValue("yy".search(/(?<key>p)|(?<key>q)/u),-1);"# = some true := by kernel_rfl

theorem find_scalar : checked r#"assert.sameValue("\uD83D\uDE00q".search(/(?<key>p)|(?<key>q)/u),2);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAlternative.Controls

#print axioms JsProof.Test262.RegExpAlternative.Controls.find_first
#print axioms JsProof.Test262.RegExpAlternative.Controls.find_global
#print axioms JsProof.Test262.RegExpAlternative.Controls.find_absent
#print axioms JsProof.Test262.RegExpAlternative.Controls.find_scalar

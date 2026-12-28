import Test262RegExpNameReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem label_astral : checked r#"assert.sameValue(/(?<𝒜>.)/u[Symbol.replace]("🍏b", "$<𝒜>!"), "🍏!b");"# = some true := by kernel_rfl

theorem label_dollar : checked r#"assert.sameValue(/(?<$𝟮>q)/gu[Symbol.replace]("qq", "+$<$𝟮>"), "+q+q");"# = some true := by kernel_rfl

theorem label_spelling : checked r#"assert.sameValue(/(?<\u006E>q)/[Symbol.replace]("pq", "$<n>$<n>"), "pqq");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameReplace.Controls

#print axioms JsProof.Test262.RegExpNameReplace.Controls.label_astral
#print axioms JsProof.Test262.RegExpNameReplace.Controls.label_dollar
#print axioms JsProof.Test262.RegExpNameReplace.Controls.label_spelling

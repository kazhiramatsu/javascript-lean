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

theorem multi_switch : checked r#"assert.sameValue(/(?<a>.)(?<b>.)/g[Symbol.replace]("ABCDE", "$<b>$1"), "BADCE");"# = some true := by kernel_rfl

theorem multi_tokens : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$'$<k>$`"), "prqpr");"# = some true := by kernel_rfl

theorem multi_numeric : checked r#"assert.sameValue(/(?<t>u)/g[Symbol.replace]("uvu", "$10"), "u0vu0");"# = some true := by kernel_rfl

theorem multi_dots : checked r#"assert.sameValue(/./gu[Symbol.replace]("🍏k", "[$&]"), "[🍏][k]");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameReplace.Controls

#print axioms JsProof.Test262.RegExpNameReplace.Controls.multi_switch
#print axioms JsProof.Test262.RegExpNameReplace.Controls.multi_tokens
#print axioms JsProof.Test262.RegExpNameReplace.Controls.multi_numeric
#print axioms JsProof.Test262.RegExpNameReplace.Controls.multi_dots

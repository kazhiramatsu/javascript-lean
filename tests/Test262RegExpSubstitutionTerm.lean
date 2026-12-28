import Test262RegExpSubstitution
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSubstitution.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem term_single : checked r#"assert.sameValue(/r(t)(u)?(.)/[Symbol.replace]("XrtvZ", "$1$2$3-$4"), "Xtv-$4Z");"# = some true := by kernel_rfl

theorem term_double : checked r#"assert.sameValue(/r(t)(u)?(.)/[Symbol.replace]("XrtvZ", "$01$02$03-$04-$00-$10"), "Xtv-$04-$00-t0Z");"# = some true := by kernel_rfl

theorem term_rest : checked r#"assert.sameValue(/k/[Symbol.replace]("pkq", "_$`_$&_$'_$$_$"), "p_p_k_q_$_$q");"# = some true := by kernel_rfl

theorem term_missing : checked r#"assert.sameValue(/z/[Symbol.replace]("abcd", "$'"), "abcd");"# = some true := by kernel_rfl

theorem term_repeat : checked r#"assert.sameValue(/(a)/g[Symbol.replace]("baac", "<$1>"), "b<a><a>c");"# = some true := by kernel_rfl

theorem term_literal : checked r#"assert.sameValue(/z/[Symbol.replace]("Pz", "$<id>$0$$"), "P$<id>$0$");"# = some true := by kernel_rfl

theorem term_gap : checked r#"assert.sameValue(/(b)/g[Symbol.replace]("abbc", "$`"), "aaabc");"# = some true := by kernel_rfl

theorem term_quoted : checked r#"assert.sameValue(/m/[Symbol.replace]("kmq", "\\$"), "k\\$q");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSubstitution.Controls

#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_single
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_double
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_rest
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_missing
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_repeat
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_literal
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_gap
#print axioms JsProof.Test262.RegExpSubstitution.Controls.term_quoted

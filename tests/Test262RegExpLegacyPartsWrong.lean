import Test262RegExpLegacyParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_tail : checked r#"var observed;
observed = /[\c2]/.exec("\x12"); assert.sameValue(observed[0], "\x12");
observed = /\c2/.exec("\x12"); assert.sameValue(observed, null);
observed = /\c3/.exec("\x13"); assert.sameValue(observed, null);
observed = /[\c_]+/.exec("\x1f\x1f"); assert.sameValue(observed[0], "\x1f");"# = some false := by kernel_rfl

theorem wrong_trunc : checked r#"assert.sameValue(/\527/.exec("*7")[0], "*");"# = some false := by kernel_rfl

theorem wrong_assertion : checked r#"assert.sameValue(/.(?=p)+?/.exec("yxp")[0], "y");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyParts.Controls

#print axioms JsProof.Test262.RegExpLegacyParts.Controls.wrong_tail
#print axioms JsProof.Test262.RegExpLegacyParts.Controls.wrong_trunc
#print axioms JsProof.Test262.RegExpLegacyParts.Controls.wrong_assertion

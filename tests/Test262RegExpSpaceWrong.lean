import Test262RegExpSpace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSpace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_mark : checked r#"var ch = String.fromCharCode(65279);
assert.sameValue(ch.replace(/\S+/g, "Q"), "Q", "checked");"# = some false := by kernel_rfl

theorem wrong_runs : checked r#"assert.sameValue("\u2003x\u2028 ".replace(/\s+/g, "-"), "-x--");"# = some false := by kernel_rfl

theorem wrong_late : checked r#"assert.sameValue("abc".replace(/\s+/g, "<"), "abc");
assert.sameValue("zz".replace(/\S+/g, "?"), "??");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSpace.Controls

#print axioms JsProof.Test262.RegExpSpace.Controls.wrong_mark
#print axioms JsProof.Test262.RegExpSpace.Controls.wrong_runs
#print axioms JsProof.Test262.RegExpSpace.Controls.wrong_late

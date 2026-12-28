import Test262RegExpCompileFlags
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileFlags.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_order : checked r#"let r = /(?:)/y; r.compile("", "sgi"); assert.sameValue(r.flags, "sgi");"# = some false := by kernel_rfl

theorem wrong_stale : checked r#"let r = /(?:)/y; r.compile("", "i"); assert.sameValue(r.flags, "y");"# = some false := by kernel_rfl

theorem wrong_union : checked r#"let r = /(?:)/y; r.compile("", "i"); assert.sameValue(r.flags, "iy");"# = some false := by kernel_rfl

theorem wrong_extra : checked r#"let r = /(?:)/y; r.compile("", "si"); assert.sameValue(r.flags, "gis");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileFlags.Controls

#print axioms JsProof.Test262.RegExpCompileFlags.Controls.wrong_order
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.wrong_stale
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.wrong_union
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.wrong_extra

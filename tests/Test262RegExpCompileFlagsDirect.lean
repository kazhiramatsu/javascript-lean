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

theorem direct_order : checked r#"let r = /(?:)/y; r.compile("", "sgi"); assert.sameValue(r.flags, "gis");"# = some true := by kernel_rfl

theorem direct_empty : checked r#"let cursor = /(?:)/gd; cursor.compile("", ""); assert.sameValue(cursor.flags, "");"# = some true := by kernel_rfl

theorem direct_sets : checked r#"let pat = /(?:)/u; pat.compile("(?:)", "ymvids"); assert.sameValue(pat.flags, "dimsvy");"# = some true := by kernel_rfl

theorem direct_all : checked r#"let abc = /(?:)/; abc.compile("(?:)", "yusmigd"); assert.sameValue(abc.flags, "dgimsuy");"# = some true := by kernel_rfl

theorem direct_again : checked r#"let r = /(?:)/y; r.compile("", "sgi"); assert.sameValue(r.flags, "gis"); r.compile("", "ud"); assert.sameValue(r.flags, "du", "reused");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileFlags.Controls

#print axioms JsProof.Test262.RegExpCompileFlags.Controls.direct_order
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.direct_empty
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.direct_sets
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.direct_all
#print axioms JsProof.Test262.RegExpCompileFlags.Controls.direct_again

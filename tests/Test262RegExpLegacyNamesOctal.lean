import Test262RegExpLegacyNames
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyNames.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem octal_class : checked r#"assert(/\1\k/.test("\x01k")); assert(!/\1\k/.test("k"));"# = some true := by kernel_rfl

theorem octal_ref : checked r#"assert(/\1(a)\k/.test("ak")); assert(!/(a)\1\k/.test("ak"));"# = some true := by kernel_rfl

theorem octal_short : checked r#"assert.compareArray(["bx", "x"],"bx".match(/\b\x62(x)/));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyNames.Controls

#print axioms JsProof.Test262.RegExpLegacyNames.Controls.octal_class
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.octal_ref
#print axioms JsProof.Test262.RegExpLegacyNames.Controls.octal_short

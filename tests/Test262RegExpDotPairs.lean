import Test262RegExpDot
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDot.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem pairs_unit : checked r#"for(let rx of [/^.$/,/^.$/sm]){assert(!rx.test("\uD811\uDCAB"));assert(!rx.test("\u{10AB1}"));}"# = some true := by kernel_rfl

theorem pairs_supplementary : checked r#"for(let rx of [/^.$/su,/^.$/ums]){assert(rx.test("\uD811\uDCAB"), "escaped");assert(rx.test("𝄆"));}"# = some true := by kernel_rfl

theorem pairs_lone : checked r#"for(let rx of [/^.$/u,/^.$/m]){assert(rx.test("\ud800"));assert(rx.test("\udce2"));}"# = some true := by kernel_rfl

theorem pairs_null : checked r#"for(let rx of [/^.$/s,/^.$/um]){assert(rx.test("\x00"));assert(rx.test("\uFEFF"));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDot.Controls

#print axioms JsProof.Test262.RegExpDot.Controls.pairs_unit
#print axioms JsProof.Test262.RegExpDot.Controls.pairs_supplementary
#print axioms JsProof.Test262.RegExpDot.Controls.pairs_lone
#print axioms JsProof.Test262.RegExpDot.Controls.pairs_null

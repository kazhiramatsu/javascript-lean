import Test262RegExpContext
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpContext.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_scoped : checked r#"assert(/(?i:w)Q/.test("WQ"));"# = some true := by kernel_rfl

theorem flags_remove : checked r#"assert(!/x(?-i:y)/i.test("XY"));"# = some true := by kernel_rfl

theorem flags_alternative : checked r#"assert(!/(?i:x)|q/.test("Q"));"# = some true := by kernel_rfl

theorem flags_nesting : checked r#"assert(/(?m-s:^X(?s:.))/.test("\nX\r"));"# = some true := by kernel_rfl

theorem flags_local_ref : checked r#"assert(/(Z)(?i:\1)/.test("Zz"));"# = some true := by kernel_rfl

theorem flags_code : checked r#"assert(/\cA\u002A\x7a\0/.test("\u0001*z\0"));"# = some true := by kernel_rfl

theorem flags_trailing_minus : checked r#"assert(/(?s-:.)/.test("\n"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpContext.Controls

#print axioms JsProof.Test262.RegExpContext.Controls.flags_scoped
#print axioms JsProof.Test262.RegExpContext.Controls.flags_remove
#print axioms JsProof.Test262.RegExpContext.Controls.flags_alternative
#print axioms JsProof.Test262.RegExpContext.Controls.flags_nesting
#print axioms JsProof.Test262.RegExpContext.Controls.flags_local_ref
#print axioms JsProof.Test262.RegExpContext.Controls.flags_code
#print axioms JsProof.Test262.RegExpContext.Controls.flags_trailing_minus

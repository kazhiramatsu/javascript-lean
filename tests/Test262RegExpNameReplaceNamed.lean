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

theorem named_omission : checked r#"assert.sameValue(/(q)/[Symbol.replace]("pqr", "$<missing>$1"), "p$<missing>qr");"# = some true := by kernel_rfl

theorem named_present : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$<missing>$1"), "pqr");"# = some true := by kernel_rfl

theorem named_brackets : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$<$1>"), "pr");"# = some true := by kernel_rfl

theorem named_unclosed : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$<k"), "p$<kr");"# = some true := by kernel_rfl

theorem named_literal : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$$<k>-$&"), "p$<k>-qr");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameReplace.Controls

#print axioms JsProof.Test262.RegExpNameReplace.Controls.named_omission
#print axioms JsProof.Test262.RegExpNameReplace.Controls.named_present
#print axioms JsProof.Test262.RegExpNameReplace.Controls.named_brackets
#print axioms JsProof.Test262.RegExpNameReplace.Controls.named_unclosed
#print axioms JsProof.Test262.RegExpNameReplace.Controls.named_literal

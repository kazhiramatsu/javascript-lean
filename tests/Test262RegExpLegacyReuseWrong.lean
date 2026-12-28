import Test262RegExpLegacyReuse
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyReuse.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_union : checked r#"let rx = /[\\j-n]/
assert(rx.test("\\"))
assert(rx.test("a"))
assert(rx.test("k"))"# = some false := by kernel_rfl

theorem wrong_binding : checked r#"const testRx = /b/; assert(!testRx.test("c")); assert(!testRx.test("b"));"# = some false := by kernel_rfl

theorem wrong_hyphen : checked r#"const rx = /[\d-x]/; assert(!rx.test("-"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyReuse.Controls

#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.wrong_union
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.wrong_binding
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.wrong_hyphen

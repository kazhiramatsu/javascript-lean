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

theorem live_slash : checked r#"let rx = /[\\j-n]/
assert(rx.test("\\"))
assert(!rx.test("a"))
assert(rx.test("k"))"# = some true := by kernel_rfl

theorem live_escape : checked r#"const rx = /[\c_]/; assert(rx.test("\x1f")); assert(!rx.test("_"));"# = some true := by kernel_rfl

theorem live_asi : checked r#"let letter = /a/ /*new
line*/assert(letter.test("ba"))
assert(!letter.test("x"))"# = some true := by kernel_rfl

theorem cr_terminates : checked "let a = /a/\rassert(a.test(\"a\"))" = some true := by kernel_rfl

theorem live_cell : checked r#"const pat = /(a)\1/; assert(pat.test("aa")); assert(!pat.test("a")); assert(pat.test("aa"));"# = some true := by kernel_rfl

theorem live_end : checked r#"let p = /\x/; assert(p.test("x"), "short")"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyReuse.Controls

#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.live_slash
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.live_escape
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.live_asi
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.cr_terminates
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.live_cell
#print axioms JsProof.Test262.RegExpLegacyReuse.Controls.live_end

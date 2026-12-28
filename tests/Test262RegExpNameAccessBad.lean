import Test262RegExpNameAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_spacing : checked r#"assert.sameValue("x", /(?<é>x)/u.exec("axc").groups.e\u0301);"# = some false := by kernel_rfl

theorem bad_case : checked r#"assert.sameValue("x", /(?<x>x)/.exec("axc").groups.X);"# = some false := by kernel_rfl

theorem bad_value : checked r#"assert.sameValue("z", /(?<a>x)/u.exec("axc").groups.a);"# = some false := by kernel_rfl

theorem bad_absent : checked r#"assert(RegExp("(?<z>Z)").test("z"));"# = some false := by kernel_rfl

theorem bad_newline : checked r#"assert(/(?<g>.)/u.test("\n"));"# = some false := by kernel_rfl

theorem bad_end : checked r#"assert.sameValue("x", /(?<_>x)/u.exec("axc").groups._);
assert.sameValue("x", /(?<$>x)/u.exec("axc").groups._);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNameAccess.Controls

#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_spacing
#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_case
#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_value
#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_absent
#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_newline
#print axioms JsProof.Test262.RegExpNameAccess.Controls.bad_end

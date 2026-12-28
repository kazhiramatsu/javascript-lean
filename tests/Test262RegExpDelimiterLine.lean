import Test262RegExpDelimiter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDelimiter.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem line_slash : checked r#"assert.sameValue(/a\/b/.exec("0a/b").index,1);"# = some true := by kernel_rfl

theorem line_union : checked r#"assert.sameValue(/(\.(?!net)|\/)/.exec("a.net/x")[1],"/");"# = some true := by kernel_rfl

theorem line_class : checked r#"assert.sameValue(/[/:]+/.exec("p://z")[0],"://");"# = some true := by kernel_rfl

theorem line_colon : checked r#"assert.sameValue(/([Ll]ean)?(?=\:)/.exec("XLean:")[1],"Lean");"# = some true := by kernel_rfl

theorem line_comment : checked r#"/* a / b */assert(/\/\//.test("//"));"# = some true := by kernel_rfl

theorem line_even : checked r#"assert.sameValue(/\\/.exec("a\\b").index,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDelimiter.Controls

#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_slash
#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_union
#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_class
#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_colon
#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_comment
#print axioms JsProof.Test262.RegExpDelimiter.Controls.line_even

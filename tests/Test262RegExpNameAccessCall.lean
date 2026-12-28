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

theorem call_regexp : checked r#"assert(RegExp("(?<\\u{3B4}>x)").test("x"));"# = some true := by kernel_rfl

theorem call_option : checked r#"assert(RegExp("(?<δ>x)", "u").test("zx"), "named");"# = some true := by kernel_rfl

theorem call_fixed : checked r#"assert(/(?<x\uD801\uDCA4>.)/u.test("z"));"# = some true := by kernel_rfl

theorem call_group : checked r#"assert((/(?<t>.)/).test("Z"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameAccess.Controls

#print axioms JsProof.Test262.RegExpNameAccess.Controls.call_regexp
#print axioms JsProof.Test262.RegExpNameAccess.Controls.call_option
#print axioms JsProof.Test262.RegExpNameAccess.Controls.call_fixed
#print axioms JsProof.Test262.RegExpNameAccess.Controls.call_group

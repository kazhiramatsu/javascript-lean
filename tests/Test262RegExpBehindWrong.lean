import Test262RegExpBehind
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBehind.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_backtrack : checked r#"assert.notSameValue("aaxa".match(/(?<=([a]+)).\1/),null);"# = some false := by kernel_rfl

theorem wrong_order : checked r#"assert.sameValue("az.az".match(/(?<=([az]+)).\1/)[1],"za");"# = some false := by kernel_rfl

theorem wrong_slice : checked r#"assert.notSameValue("xxx".slice(2).match(/(?=(x))(?<=\1)/),null);"# = some false := by kernel_rfl

theorem wrong_negative : checked r#"assert.sameValue("b".match(/(?=(b))(?<!\1)/),null);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpBehind.Controls

#print axioms JsProof.Test262.RegExpBehind.Controls.wrong_backtrack
#print axioms JsProof.Test262.RegExpBehind.Controls.wrong_order
#print axioms JsProof.Test262.RegExpBehind.Controls.wrong_slice
#print axioms JsProof.Test262.RegExpBehind.Controls.wrong_negative

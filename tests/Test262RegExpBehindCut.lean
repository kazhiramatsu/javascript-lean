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

theorem cut_scoped : checked r#"var cut = "Yyy".slice(2); assert.sameValue(cut.match(/(?=(y))(?<=\1)y/),null,"subject"); assert.notSameValue(cut.match(/(?=(Y))(?<!\1)y/i),null);"# = some true := by kernel_rfl

theorem cut_same : checked r#"assert.notSameValue("aA".match(/(?=(a))(?<=\1)a/i),null);"# = some true := by kernel_rfl

theorem cut_trim : checked r#"assert.sameValue("aabbaabb".slice(1).match(/(?=(aabb))(?<=\1)/),null);"# = some true := by kernel_rfl

theorem cut_full : checked r#"assert.sameValue("aabbaabb".match(/(?=(aabb))(?<=\1)/)[1],"aabb");"# = some true := by kernel_rfl

theorem cut_empty : checked r#"assert.sameValue("aa".slice(9).match(/(?=(a))(?<!\1)/),null);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBehind.Controls

#print axioms JsProof.Test262.RegExpBehind.Controls.cut_scoped
#print axioms JsProof.Test262.RegExpBehind.Controls.cut_same
#print axioms JsProof.Test262.RegExpBehind.Controls.cut_trim
#print axioms JsProof.Test262.RegExpBehind.Controls.cut_full
#print axioms JsProof.Test262.RegExpBehind.Controls.cut_empty

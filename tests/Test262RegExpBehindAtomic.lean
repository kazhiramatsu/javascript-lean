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

theorem atomic_greedy : checked r#"assert.sameValue("abbdbb".match(/(?<=([ab]+)).\1/),null);"# = some true := by kernel_rfl

theorem atomic_order : checked r#"assert.sameValue("abxab".match(/(?<=([ab]+)).\1/)[1],"ab");"# = some true := by kernel_rfl

theorem atomic_negative : checked r#"assert.notSameValue("x".match(/(?<!([ac]+)).\1/),null);"# = some true := by kernel_rfl

theorem atomic_lines : checked r#"assert.sameValue("a\na".match(/(?<=([a]+)).\1/),null);"# = some true := by kernel_rfl

theorem atomic_fold : checked r#"assert.sameValue("bAaBA".match(/(?<=([ab]+)).\1/i)[1],"bA");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBehind.Controls

#print axioms JsProof.Test262.RegExpBehind.Controls.atomic_greedy
#print axioms JsProof.Test262.RegExpBehind.Controls.atomic_order
#print axioms JsProof.Test262.RegExpBehind.Controls.atomic_negative
#print axioms JsProof.Test262.RegExpBehind.Controls.atomic_lines
#print axioms JsProof.Test262.RegExpBehind.Controls.atomic_fold

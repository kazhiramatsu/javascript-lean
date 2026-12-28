import Test262RegExpUnicodeExec
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeExec.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_nested : checked r#"var match=/(.)/u.exec('😁');assert(match!==null);assert.sameValue(match.length,2);assert.sameValue(match[1].length,2);assert.sameValue(match[1][0],'\uD83D');assert.sameValue(match[1][1],'\uDE01');"# = some true := by kernel_rfl

theorem value_single : checked r#"var item=/./u.exec('\udf02');assert.sameValue(item[0].length,1);assert.sameValue(item[0][0],'\udf02');"# = some true := by kernel_rfl

theorem value_miss : checked r#"assert.sameValue(/\uDE01/u.exec('a\uD83D\uDE01'),null);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeExec.Controls

#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.value_nested
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.value_single
#print axioms JsProof.Test262.RegExpUnicodeExec.Controls.value_miss

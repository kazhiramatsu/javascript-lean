import Test262RegExpOverride
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpOverride.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem apply_escaped : checked r#"try{throw new Test262Error("generated"+(RegExp(new RegExp("\q"),"9")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem apply_bound : checked r#"var opts=7;try{throw new Test262Error("generated"+(RegExp(/[x-y]?/,opts)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem apply_string : checked r#"var opt="ii";try{throw new Test262Error("generated"+(RegExp(RegExp("k"),opt)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem apply_override : checked r#"try{throw new Test262Error("generated"+(RegExp(/k/i,"gg")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpOverride.Controls

#print axioms JsProof.Test262.RegExpOverride.Controls.apply_escaped
#print axioms JsProof.Test262.RegExpOverride.Controls.apply_bound
#print axioms JsProof.Test262.RegExpOverride.Controls.apply_string
#print axioms JsProof.Test262.RegExpOverride.Controls.apply_override

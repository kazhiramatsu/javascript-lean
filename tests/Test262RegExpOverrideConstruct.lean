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

theorem construct_object : checked r#"try{throw new Test262Error("generated"+(new RegExp(/s?s/gim,{})));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem construct_digit : checked r#"try{throw new Test262Error("generated"+(new RegExp(/r/,2)));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem construct_conflict : checked r#"try{throw new Test262Error("generated"+(new RegExp(new RegExp("z","gm"),"uv")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpOverride.Controls

#print axioms JsProof.Test262.RegExpOverride.Controls.construct_object
#print axioms JsProof.Test262.RegExpOverride.Controls.construct_digit
#print axioms JsProof.Test262.RegExpOverride.Controls.construct_conflict

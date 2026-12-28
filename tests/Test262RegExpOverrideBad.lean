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

theorem bad_original : checked r#"try{throw new Test262Error("generated"+(RegExp(/s/i,"i")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some false := by kernel_rfl

theorem bad_other : checked r#"try{throw new Test262Error("generated"+(new RegExp(/r/g,"mi")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some false := by kernel_rfl

theorem bad_empty : checked r#"try{throw new Test262Error("generated"+(RegExp(/z/y,"")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some false := by kernel_rfl

theorem bad_escaped : checked r#"try{throw new Test262Error("generated"+(new RegExp(new RegExp("foo"),"\x75")));}catch(fault){assert.sameValue(fault instanceof SyntaxError,true);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpOverride.Controls

#print axioms JsProof.Test262.RegExpOverride.Controls.bad_original
#print axioms JsProof.Test262.RegExpOverride.Controls.bad_other
#print axioms JsProof.Test262.RegExpOverride.Controls.bad_empty
#print axioms JsProof.Test262.RegExpOverride.Controls.bad_escaped

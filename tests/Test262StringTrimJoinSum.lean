import Test262StringTrimJoin
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringTrimJoin.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sum_object : checked r#"var first='x'+{}+12;var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');"# = some true := by kernel_rfl

theorem sum_nullchar : checked r#"var first='\u0000' + 3n + true;var next='\n'+first+'\t';assert.sameValue(next.trim(),first,'retained');"# = some true := by kernel_rfl

theorem sum_spaces : checked r#"var first='t'+ '  '+false;var next=' '+first+' ';assert.sameValue(next.trim(),first,'retained');"# = some true := by kernel_rfl

theorem sum_explicit : checked r#"var first='[object Object]';var next=''+{};assert.sameValue(next.trim(),first,'retained');"# = some true := by kernel_rfl

end JsProof.Test262.StringTrimJoin.Controls

#print axioms JsProof.Test262.StringTrimJoin.Controls.sum_object
#print axioms JsProof.Test262.StringTrimJoin.Controls.sum_nullchar
#print axioms JsProof.Test262.StringTrimJoin.Controls.sum_spaces
#print axioms JsProof.Test262.StringTrimJoin.Controls.sum_explicit

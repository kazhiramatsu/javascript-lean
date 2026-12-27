import Test262StringAnnexSubstr
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringAnnexSubstr.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_position : checked r#"assert.sameValue('petals'.substr(-3,2),'et');"# = some false := by kernel_rfl

theorem errors_span : checked r#"assert.sameValue('petals'.substr(1,3),'et');"# = some false := by kernel_rfl

theorem errors_stop : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};var early={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){'x'.substr(early,n);});assert.sameValue(seen,1);"# = some false := by kernel_rfl

theorem errors_count : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,0);"# = some false := by kernel_rfl

theorem errors_explicit : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'petals');"# = some false := by kernel_rfl

end JsProof.Test262.StringAnnexSubstr.Controls

#print axioms JsProof.Test262.StringAnnexSubstr.Controls.errors_position
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.errors_span
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.errors_stop
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.errors_count
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.errors_explicit

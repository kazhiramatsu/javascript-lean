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

theorem effects_receiver : checked r#"const method=String.prototype.substr;assert.sameValue(typeof method,'function');assert.throws(TypeError,function(){method.call(null,2);});"# = some true := by kernel_rfl

theorem effects_coercion : checked r#"var x={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.substr.call(x);});"# = some true := by kernel_rfl

theorem effects_early : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};var early={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){'x'.substr(early,n);});assert.sameValue(seen,0);"# = some true := by kernel_rfl

theorem effects_symbol : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};var bad=Symbol('position');assert.throws(TypeError,function(){'x'.substr(bad,n);});assert.sameValue(seen,0);"# = some true := by kernel_rfl

theorem effects_length : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};assert.sameValue('petals'.substr(0,n),'');assert.sameValue(seen,1);"# = some true := by kernel_rfl

theorem effects_end : checked r#"var seen=0;var n={valueOf:function(){seen+=1;}};var early={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){''.substr(n,early);});assert.sameValue(seen,1);"# = some true := by kernel_rfl

end JsProof.Test262.StringAnnexSubstr.Controls

#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_receiver
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_coercion
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_early
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_symbol
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_length
#print axioms JsProof.Test262.StringAnnexSubstr.Controls.effects_end

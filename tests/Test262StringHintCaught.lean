import Test262StringHint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringHint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem caught_fresh : checked r#"try{var m={toString:function(){return new Object();}}
String(m);throw new Test262Error('expected');}catch(x){if((x instanceof TypeError)!==true){throw new Test262Error('cause '+(x));}}"# = some true := by kernel_rfl

theorem caught_fallback : checked r#"try{var m={toString:function(){return {}},valueOf:function(){return 'ok'}}
if(String(m)!=='ok'){throw new Test262Error('expectation');}}catch(x){throw new Test262Error('unexpected '+(x));}"# = some true := by kernel_rfl

theorem caught_wrong : checked r#"try{var m={toString:function(){throw 'text'}};String(m);throw new Test262Error('missing');}catch(x){if((x instanceof TypeError)!==true){throw new Test262Error('type');}}"# = some false := by kernel_rfl

theorem caught_thrown : checked r#"try{var m={toString:function(){return {}},valueOf:function(){throw 'text'}};if(String(m)!=='ok'){throw new Test262Error('expectation');}}catch(x){throw new Test262Error('catch');}"# = some false := by kernel_rfl

end JsProof.Test262.StringHint.Controls

#print axioms JsProof.Test262.StringHint.Controls.caught_fresh
#print axioms JsProof.Test262.StringHint.Controls.caught_fallback
#print axioms JsProof.Test262.StringHint.Controls.caught_wrong
#print axioms JsProof.Test262.StringHint.Controls.caught_thrown

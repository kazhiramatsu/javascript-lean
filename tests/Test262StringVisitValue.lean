import Test262StringVisit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringVisit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_direct : checked r#"let first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);"# = some true := by kernel_rfl

theorem value_fallback : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;return 81;}};assert.sameValue(String.prototype.trim.call(origin),'81');assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

theorem value_order : checked r#"let first=false;var again=false;var rec={valueOf(){again=true;return 'other';},toString(){first=true;return ' trim! ';},};assert.sameValue(String.prototype.trimStart.call(rec),'trim! ');assert(first,'string method ran');assert.sameValue(again,false);"# = some true := by kernel_rfl

theorem value_instance : checked r#"let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);"# = some true := by kernel_rfl

theorem value_derived : checked r#"let first=false;var again=false;var parentBox={toString:function(){first=true;return {};}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;return true;};assert.sameValue(String.prototype.trim.call(origin),'true');assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

theorem value_same : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;return -0;}};assert.sameValue(String.prototype.trimEnd.call(origin),'0');assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

end JsProof.Test262.StringVisit.Controls

#print axioms JsProof.Test262.StringVisit.Controls.value_direct
#print axioms JsProof.Test262.StringVisit.Controls.value_fallback
#print axioms JsProof.Test262.StringVisit.Controls.value_order
#print axioms JsProof.Test262.StringVisit.Controls.value_instance
#print axioms JsProof.Test262.StringVisit.Controls.value_derived
#print axioms JsProof.Test262.StringVisit.Controls.value_same

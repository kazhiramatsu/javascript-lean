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

theorem thrown_first : checked r#"let first=false;var again=false;const origin={toString(){first=true;throw new Test262Error();},valueOf:function(){again=true;return 1;}};assert.throws(Test262Error,function(){String.prototype.trim.call(origin);});assert(first,'string method ran');assert.sameValue(again,false);"# = some true := by kernel_rfl

theorem thrown_last : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;throw new Test262Error();}};assert.throws(Test262Error,function(){String.prototype.isWellFormed.call(origin);});assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

theorem thrown_objects : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;return {};}};assert.throws(TypeError,function(){String.prototype.trim.call(origin);});assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

theorem thrown_derived : checked r#"let first=false;var again=false;var parentBox={toString:function(){first=true;return {};}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;return {};};assert.throws(TypeError,function(){String.prototype.trim.call(origin);});assert(first,'string method ran');assert.sameValue(again,true);"# = some true := by kernel_rfl

end JsProof.Test262.StringVisit.Controls

#print axioms JsProof.Test262.StringVisit.Controls.thrown_first
#print axioms JsProof.Test262.StringVisit.Controls.thrown_last
#print axioms JsProof.Test262.StringVisit.Controls.thrown_objects
#print axioms JsProof.Test262.StringVisit.Controls.thrown_derived

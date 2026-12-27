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

theorem errors_stale : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;return 'a';}};assert.sameValue(String.prototype.trim.call(origin),'a');assert(first,'string method ran');assert.sameValue(again,false);"# = some false := by kernel_rfl

theorem errors_order : checked r#"let first=false;var again=false;const origin={toString(){first=true;return 'a';},valueOf:function(){again=true;return 'b';}};assert.sameValue(String.prototype.trim.call(origin),'a');assert(first,'string method ran');assert.sameValue(again,true);"# = some false := by kernel_rfl

theorem errors_thrown : checked r#"let first=false;var again=false;const origin={toString(){first=true;return {};},valueOf:function(){again=true;return {};}};assert.throws(TypeError,function(){String.prototype.trim.call(origin);});assert(first,'string method ran');assert.sameValue(again,false);"# = some false := by kernel_rfl

theorem errors_result : checked r#"let first=false;var again=false;var parentBox={toString:function(){first=true;return 'a';}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;return 'b';};assert.sameValue(String.prototype.trim.call(origin),'b');assert(first,'string method ran');assert.sameValue(again,false);"# = some false := by kernel_rfl

end JsProof.Test262.StringVisit.Controls

#print axioms JsProof.Test262.StringVisit.Controls.errors_stale
#print axioms JsProof.Test262.StringVisit.Controls.errors_order
#print axioms JsProof.Test262.StringVisit.Controls.errors_thrown
#print axioms JsProof.Test262.StringVisit.Controls.errors_result

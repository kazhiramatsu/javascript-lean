import Test262StringVisit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringVisit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_const_flag : accepted "const first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_binding : accepted "let first=false;var again=false;const origin={toString(){missing=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_shadow : accepted "let first=false;var first=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_identifier : accepted "let Math=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_override : accepted "let first=false;var again=false;const origin={toString(){first=true;return ' x ';},toString:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_member : accepted "let first=false;var again=false;const origin={get toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_bad_arg : accepted "let first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin,other()),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_obj : accepted "let first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(again),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_expectation : accepted "let first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),origin);assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_write_value : accepted "let first=false;var again=false;const origin={toString(){first=false;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_proto : accepted "let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=function(){};Other.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_new : accepted "let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=function(){};Make.prototype=parentBox;const origin=new parentBox();origin.valueOf=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_wrong_target : accepted "let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();parentBox.valueOf=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_derived_duplicate : accepted "let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=function(){};Make.prototype=parentBox;const origin=new Make();origin.toString=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_arrow : accepted "let first=false;var again=false;var parentBox={toString:function(){first=true;return ' inherited ';}};var Make=()=>{};Make.prototype=parentBox;const origin=new Make();origin.valueOf=function(){again=true;throw new Test262Error();};assert.sameValue(String.prototype.trim.call(origin),'inherited');assert(first,'string method ran');assert.sameValue(again,false);" = false := by kernel_rfl

theorem excluded_scope : accepted "let first=false;var again=false;const origin={toString(){first=true;return ' x ';},valueOf:function(){again=true;throw new Test262Error();}};assert.sameValue(String.prototype.trim.call(origin),'x');assert(first,'string method ran');assert.sameValue(again,false);assert(hidden);" = false := by kernel_rfl

end JsProof.Test262.StringVisit.Boundary

#print axioms JsProof.Test262.StringVisit.Boundary.excluded_const_flag
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_identifier
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_override
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_member
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_bad_arg
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_obj
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_expectation
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_write_value
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_proto
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_new
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_derived_duplicate
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_arrow
#print axioms JsProof.Test262.StringVisit.Boundary.excluded_scope

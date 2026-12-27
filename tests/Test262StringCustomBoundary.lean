import Test262StringCustom
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCustom.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_scope : accepted "var shape={toString:function(){return someOther;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_asi : accepted "var shape={toString:function(){return\nhelper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_side : accepted "var shape={toString:function(){return helper;function helper(){work()}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_computed : accepted "var shape={[getKey()]:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_receiver : accepted "var shape={toString:function(){return helper;function helper(){}}}; other.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_callback : accepted "var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape()); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_wrong_catch : accepted "var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(missing!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_overlap : accepted "var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var shape=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}}" = false := by kernel_rfl

theorem excluded_tail : accepted "var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'ok'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'ok'){throw new Test262Error('unexpected '+caught);}} x();" = false := by kernel_rfl

end JsProof.Test262.StringCustom.Boundary

#print axioms JsProof.Test262.StringCustom.Boundary.excluded_scope
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_asi
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_side
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_computed
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_receiver
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_callback
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_wrong_catch
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_overlap
#print axioms JsProof.Test262.StringCustom.Boundary.excluded_tail

import Test262StringCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem caught_first : checked r#"var shape={toString:function(){throw 'first'}}; shape.valueOf=function(){throw 'next'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'first'){throw new Test262Error('unexpected '+caught);}}"# = some true := by kernel_rfl

theorem caught_hoisted : checked r#"var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'after'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'after'){throw new Test262Error('unexpected '+caught);}}"# = some true := by kernel_rfl

theorem caught_ignored : checked r#"var shape={toString:function(){return 'ok'}}; shape.valueOf=function(){throw 'unexpected'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'unexpected'){throw new Test262Error('unexpected '+caught);}}"# = some false := by kernel_rfl

theorem caught_identity : checked r#"var shape={toString:function(){return helper;function helper(){}}}; shape.valueOf=function(){throw 'different'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'wrong'){throw new Test262Error('unexpected '+caught);}}"# = some false := by kernel_rfl

theorem caught_wrong : checked r#"var shape={toString:function(){throw 'first'}}; shape.valueOf=function(){throw 'second'};try{var box=new String(shape); throw new Test262Error('normal');}catch(caught){if(caught!== 'second'){throw new Test262Error('unexpected '+caught);}}"# = some false := by kernel_rfl

end JsProof.Test262.StringCustom.Controls

#print axioms JsProof.Test262.StringCustom.Controls.caught_first
#print axioms JsProof.Test262.StringCustom.Controls.caught_hoisted
#print axioms JsProof.Test262.StringCustom.Controls.caught_ignored
#print axioms JsProof.Test262.StringCustom.Controls.caught_identity
#print axioms JsProof.Test262.StringCustom.Controls.caught_wrong

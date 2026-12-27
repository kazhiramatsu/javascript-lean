import Test262StringSurface
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSurface.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_arity : checked r#"if(String.length!==1){throw new Test262Error('arity '+String.length);}"# = some true := by kernel_rfl

theorem value_inherited : checked r#"if(!(Function.prototype.isPrototypeOf(String))){throw new Test262Error('root');} Function.prototype.sampleKey=9; if(String.sampleKey!==9){throw new Test262Error('prototype '+String.sampleKey);}"# = some true := by kernel_rfl

theorem value_dynamic : checked r#"var x=new String('abcdefg'); x.valueOf=function(){return 'k'};x.toString=function(){return 'other'}; if(x!='k'){throw new Test262Error('hint');} if(x.length!==7){throw new Test262Error('length '+x.length);}"# = some true := by kernel_rfl

theorem value_rebound : checked r#"var w=new String('\ud83d\ude00'); if(w.length!==2){throw new Test262Error('pair');} w=new String; if(w.length!==0){throw new Test262Error('empty');}"# = some true := by kernel_rfl

theorem value_bad_arity : checked r#"if(String.length!==2){throw new Test262Error('arity');}"# = some false := by kernel_rfl

theorem value_bad_custom : checked r#"var s=new String('text');s.toString=function(){return 'x'};if(s.length!==1){throw new Test262Error('fixed length');}"# = some false := by kernel_rfl

theorem value_shadow : checked r#"Function.prototype.candidate=2; if(String.candidate!==3){throw new Test262Error('inherited');}"# = some false := by kernel_rfl

theorem value_unpaired : checked r#"var w=new String('\udc00'); assert.sameValue(w.length,1);"# = some true := by kernel_rfl

end JsProof.Test262.StringSurface.Controls

#print axioms JsProof.Test262.StringSurface.Controls.value_arity
#print axioms JsProof.Test262.StringSurface.Controls.value_inherited
#print axioms JsProof.Test262.StringSurface.Controls.value_dynamic
#print axioms JsProof.Test262.StringSurface.Controls.value_rebound
#print axioms JsProof.Test262.StringSurface.Controls.value_bad_arity
#print axioms JsProof.Test262.StringSurface.Controls.value_bad_custom
#print axioms JsProof.Test262.StringSurface.Controls.value_shadow
#print axioms JsProof.Test262.StringSurface.Controls.value_unpaired

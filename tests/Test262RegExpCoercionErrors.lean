import Test262RegExpCoercion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCoercion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_repeated : checked r#"try{throw new Test262Error('continued'+(new RegExp(undefined,'gg')));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem errors_null : checked r#"try{throw new Test262Error('continued'+(new RegExp('x',null)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem errors_fraction : checked r#"try{throw new Test262Error('continued'+(new RegExp('.',2.0)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem errors_boolean : checked r#"try{throw new Test262Error('continued'+(new RegExp('x',false)));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem errors_empty_method : checked r#"try{throw new Test262Error('continued'+(new RegExp('x',{toString:function(){}})));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem errors_obtained : checked r#"try{throw new Test262Error('continued'+(new RegExp('x',{toString:void 0,valueOf:function(){return 'ii';}})));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCoercion.Controls

#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_repeated
#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_null
#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_fraction
#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_boolean
#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_empty_method
#print axioms JsProof.Test262.RegExpCoercion.Controls.errors_obtained

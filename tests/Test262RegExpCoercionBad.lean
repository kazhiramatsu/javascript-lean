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

theorem bad_second : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString(){throw 'first';}},{toString(){throw 'second';}})));}catch(reason){assert.sameValue(reason,'second');}"# = some false := by kernel_rfl

theorem bad_flags : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString:function(){throw 'stop';}},'zz')));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some false := by kernel_rfl

theorem bad_fallback : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString:void 0,valueOf:function(){throw 'value';}})));}catch(reason){assert.sameValue(reason,'missing');}"# = some false := by kernel_rfl

theorem bad_syntax : checked r#"try{throw new Test262Error('continued'+(new RegExp(undefined,'ss')));}catch(reason){assert.sameValue(reason,'ss');}"# = some false := by kernel_rfl

theorem bad_order : checked r#"try{throw new Test262Error('continued'+(new RegExp('[',{toString(){throw 'opts';}})));}catch(reason){assert.sameValue(reason instanceof SyntaxError,true);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCoercion.Controls

#print axioms JsProof.Test262.RegExpCoercion.Controls.bad_second
#print axioms JsProof.Test262.RegExpCoercion.Controls.bad_flags
#print axioms JsProof.Test262.RegExpCoercion.Controls.bad_fallback
#print axioms JsProof.Test262.RegExpCoercion.Controls.bad_syntax
#print axioms JsProof.Test262.RegExpCoercion.Controls.bad_order

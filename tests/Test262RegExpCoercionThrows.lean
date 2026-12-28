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

theorem throws_first : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString(){throw 'first';}},{toString(){throw 'second';}})));}catch(reason){assert.sameValue(reason,'first');}"# = some true := by kernel_rfl

theorem throws_before_parse : checked r#"try{throw new Test262Error('continued'+(RegExp({toString:function(){throw 'stop';}},'zz')));}catch(reason){assert.sameValue(reason,'stop');}"# = some true := by kernel_rfl

theorem throws_options : checked r#"try{throw new Test262Error('continued'+(new RegExp('[',{toString(){throw 'opts';}})));}catch(reason){assert.sameValue(reason,'opts');}"# = some true := by kernel_rfl

theorem throws_fallback : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString:void 0,valueOf:function(){throw 'fallback';}})));}catch(reason){assert.sameValue(reason,'fallback');}"# = some true := by kernel_rfl

theorem throws_later : checked r#"try{throw new Test262Error('continued'+(new RegExp('x',{toString:void 0,valueOf:function(){throw 'later';}})));}catch(reason){assert.sameValue(reason,'later');}"# = some true := by kernel_rfl

theorem throws_symbol : checked r#"try{throw new Test262Error('continued'+(new RegExp({[Symbol.toPrimitive](){throw 'early';},toString(){throw 'ordinary';}},'gg')));}catch(reason){assert.sameValue(reason,'early');}"# = some true := by kernel_rfl

theorem throws_object : checked r#"try{throw new Test262Error('continued'+(new RegExp({toString(){return {};},valueOf(){throw 'late';}},'g')));}catch(reason){assert.sameValue(reason,'late');}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCoercion.Controls

#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_first
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_before_parse
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_options
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_fallback
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_later
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_symbol
#print axioms JsProof.Test262.RegExpCoercion.Controls.throws_object

import Test262RegExpThrow
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpThrow.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem subject_first : checked r#"try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}"# = some true := by kernel_rfl

theorem subject_fallback : checked r#"try{throw new Test262Error('result '+(/x/.test({toString:void 0,valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'second');}"# = some true := by kernel_rfl

theorem subject_primitive : checked r#"try{throw new Test262Error('result '+(/[ab]/.exec({toString:function(){throw 'first'},[Symbol.toPrimitive](){throw 'direct';}})));}catch(x){assert.sameValue(x,'direct');}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpThrow.Controls

#print axioms JsProof.Test262.RegExpThrow.Controls.subject_first
#print axioms JsProof.Test262.RegExpThrow.Controls.subject_fallback
#print axioms JsProof.Test262.RegExpThrow.Controls.subject_primitive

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

theorem bad_order : checked r#"try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'second');}"# = some false := by kernel_rfl

theorem bad_fallback : checked r#"try{throw new Test262Error('result '+(/x/.test({toString:void 0,valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}"# = some false := by kernel_rfl

theorem bad_symbol : checked r#"try{throw new Test262Error('result '+(/[ab]/.exec({toString:function(){throw 'first'},[Symbol.toPrimitive](){throw 'direct';}})));}catch(x){assert.sameValue(x,'first');}"# = some false := by kernel_rfl

theorem bad_previous : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=0;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.exec('x')));}catch(x){assert.sameValue(x,'second');}"# = some false := by kernel_rfl

theorem bad_inactive : checked r#"var re=/q/;var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.test('q')));}catch(x){assert.sameValue(x,'first');}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpThrow.Controls

#print axioms JsProof.Test262.RegExpThrow.Controls.bad_order
#print axioms JsProof.Test262.RegExpThrow.Controls.bad_fallback
#print axioms JsProof.Test262.RegExpThrow.Controls.bad_symbol
#print axioms JsProof.Test262.RegExpThrow.Controls.bad_previous
#print axioms JsProof.Test262.RegExpThrow.Controls.bad_inactive

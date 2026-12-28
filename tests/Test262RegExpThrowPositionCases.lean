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

theorem position_after : checked r#"var re=/(?:ab|c)\d?/g;var m=re.exec(' abc4');var want=['ab'];want.index=1;want.input=' abc4';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.exec('x')));}catch(x){assert.sameValue(x,'second');}"# = some true := by kernel_rfl

theorem position_inactive : checked r#"var re=/q/;var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.test('q')));}catch(x){assert.sameValue(x,'second');}"# = some true := by kernel_rfl

theorem position_fallback : checked r#"var re=/q/y;var v={valueOf:void 0,toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.exec('q')));}catch(x){assert.sameValue(x,'first');}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpThrow.Controls

#print axioms JsProof.Test262.RegExpThrow.Controls.position_after
#print axioms JsProof.Test262.RegExpThrow.Controls.position_inactive
#print axioms JsProof.Test262.RegExpThrow.Controls.position_fallback

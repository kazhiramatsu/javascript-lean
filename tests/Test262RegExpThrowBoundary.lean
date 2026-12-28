import Test262RegExpThrow
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpThrow.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(assert){assert.sameValue(x,'first');}" = false := by kernel_rfl

theorem excluded_caught : accepted "try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(y,'first');}" = false := by kernel_rfl

theorem excluded_receiver : accepted "var re=/q/;var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(v.test('q')));}catch(x){assert.sameValue(x,'second');}" = false := by kernel_rfl

theorem excluded_put : accepted "var re=/q/;var v={valueOf:function(){throw 'second';},toString:function(){throw 'first'}};re.lastIndex=x;try{throw new Test262Error('result '+(re.test('q')));}catch(x){assert.sameValue(x,'second');}" = false := by kernel_rfl

theorem excluded_input : accepted "try{throw new Test262Error('result '+(/p/.exec({get toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}" = false := by kernel_rfl

theorem excluded_duplicate : accepted "try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},toString:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}" = false := by kernel_rfl

theorem excluded_outer : accepted "try{throw\nnew Test262Error('result '+(/p/.exec({toString:function(){throw 'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}" = false := by kernel_rfl

theorem excluded_inner : accepted "try{throw new Test262Error('result '+(/p/.exec({toString:function(){throw\n'first'},valueOf:function(){throw 'second';}})));}catch(x){assert.sameValue(x,'first');}" = false := by kernel_rfl

theorem excluded_extra : accepted "var re=/q/y;var v={valueOf:void 0,toString:function(){throw 'first'}};re.lastIndex=v;try{throw new Test262Error('result '+(re.exec('q')));}catch(x){assert.sameValue(x,'first');}re.test('q');" = false := by kernel_rfl

theorem excluded_symbol : accepted "try{throw new Test262Error('result '+(/[ab]/.exec({toString:function(){throw 'first'},[Symbol.iterator](){throw 'direct';}})));}catch(x){assert.sameValue(x,'direct');}" = false := by kernel_rfl

end JsProof.Test262.RegExpThrow.Boundary

#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_caught
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_put
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_input
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_outer
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_inner
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpThrow.Boundary.excluded_symbol

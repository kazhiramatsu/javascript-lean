import Test262StringIterationError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringIterationError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_direct : checked r#"var val={toString:function(){throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});"# = some true := by kernel_rfl

theorem effects_fallback : checked r#"var count=0;var val={toString(){count++;return {};},valueOf(){count++;throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});assert.sameValue(count,2);"# = some true := by kernel_rfl

theorem effects_hook : checked r#"var count=0;var val={[Symbol.toPrimitive](){count++;throw new Test262Error('hit');},toString(){count++;return 'b';}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem effects_type : checked r#"var val={[Symbol.toPrimitive]:2};assert.throws(TypeError,function(){String.prototype[Symbol.iterator].call(val);});"# = some true := by kernel_rfl

end JsProof.Test262.StringIterationError.Controls

#print axioms JsProof.Test262.StringIterationError.Controls.effects_direct
#print axioms JsProof.Test262.StringIterationError.Controls.effects_fallback
#print axioms JsProof.Test262.StringIterationError.Controls.effects_hook
#print axioms JsProof.Test262.StringIterationError.Controls.effects_type

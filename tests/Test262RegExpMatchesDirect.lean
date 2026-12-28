import Test262RegExpMatches
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatches.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_repeat : checked r#"assert.notSameValue(/c/g[Symbol.match]('cc'),null);"# = some true := by kernel_rfl

theorem direct_empty : checked r#"assert.notSameValue(/(?:)/g[Symbol.match]('x'),null);"# = some true := by kernel_rfl

theorem direct_stuck : checked r#"assert.sameValue(/q/y[Symbol.match]('pq'),null);assert.notSameValue(/q/[Symbol.match]('pq'),null);"# = some true := by kernel_rfl

theorem direct_abort : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.match].call(Symbol.match);});assert.throws(TypeError,function(){RegExp.prototype[Symbol.match].call(0);});"# = some true := by kernel_rfl

theorem direct_cast : checked r#"var item={valueOf:function(){throw new Test262Error('skip');},toString:function(){return 'A B';}};assert.notSameValue(/A B/[Symbol.match](item),null);"# = some true := by kernel_rfl

theorem direct_error : checked r#"var o={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/x/[Symbol.match](o);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatches.Controls

#print axioms JsProof.Test262.RegExpMatches.Controls.direct_repeat
#print axioms JsProof.Test262.RegExpMatches.Controls.direct_empty
#print axioms JsProof.Test262.RegExpMatches.Controls.direct_stuck
#print axioms JsProof.Test262.RegExpMatches.Controls.direct_abort
#print axioms JsProof.Test262.RegExpMatches.Controls.direct_cast
#print axioms JsProof.Test262.RegExpMatches.Controls.direct_error

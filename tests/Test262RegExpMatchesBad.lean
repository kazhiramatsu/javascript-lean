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

theorem bad_repeat : checked r#"assert.sameValue(/b/g[Symbol.match]('aba'),null);"# = some false := by kernel_rfl

theorem bad_empty : checked r#"assert.sameValue(/x*/g[Symbol.match](''),null);"# = some false := by kernel_rfl

theorem bad_stuck : checked r#"assert.notSameValue(/w/y[Symbol.match]('ow'),null);"# = some false := by kernel_rfl

theorem bad_cast : checked r#"var item={valueOf:function(){throw new Test262Error('skip');},toString:function(){return 'A B';}};assert.throws(Test262Error,function(){/B/[Symbol.match](item);});"# = some false := by kernel_rfl

theorem bad_abort : checked r#"assert.throws(Test262Error,function(){RegExp.prototype[Symbol.match].call(true);});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatches.Controls

#print axioms JsProof.Test262.RegExpMatches.Controls.bad_repeat
#print axioms JsProof.Test262.RegExpMatches.Controls.bad_empty
#print axioms JsProof.Test262.RegExpMatches.Controls.bad_stuck
#print axioms JsProof.Test262.RegExpMatches.Controls.bad_cast
#print axioms JsProof.Test262.RegExpMatches.Controls.bad_abort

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

theorem bad_skipped : checked r#"var val={valueOf(){throw new Test262Error('hit');},toString(){return 'ok';}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});"# = some false := by kernel_rfl

theorem bad_type : checked r#"var val={toString(){throw new Test262Error('hit');}};assert.throws(TypeError,function(){String.prototype[Symbol.iterator].call(val);});"# = some false := by kernel_rfl

theorem bad_count : checked r#"var count=0;var val={toString(){count++;return {};},valueOf(){count++;throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});assert.sameValue(count,1);"# = some false := by kernel_rfl

end JsProof.Test262.StringIterationError.Controls

#print axioms JsProof.Test262.StringIterationError.Controls.bad_skipped
#print axioms JsProof.Test262.StringIterationError.Controls.bad_type
#print axioms JsProof.Test262.StringIterationError.Controls.bad_count

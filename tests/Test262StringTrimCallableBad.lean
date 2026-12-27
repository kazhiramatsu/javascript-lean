import Test262StringTrimCallable
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringTrimCallable.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_object : checked r#"var method=function(){return 'body';};assert.sameValue(typeof(String.prototype.trim.call(method)), 'object', 'category');"# = some false := by kernel_rfl

theorem bad_original : checked r#"var method=function(){};assert.sameValue(typeof(String.prototype.trim.call(method)), 'function', 'category');"# = some false := by kernel_rfl

end JsProof.Test262.StringTrimCallable.Controls

#print axioms JsProof.Test262.StringTrimCallable.Controls.bad_object
#print axioms JsProof.Test262.StringTrimCallable.Controls.bad_original

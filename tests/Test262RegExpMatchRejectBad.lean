import Test262RegExpMatchReject
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchReject.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_constructor : checked r#"var r=/./;function apply(){r[Symbol.matchAll]('s');}r.constructor=null;assert.throws(Test262Error,apply,'check');"# = some false := by kernel_rfl

theorem bad_receiver : checked r#"var current;var apply=function(){RegExp.prototype[Symbol.matchAll].call(current,'s');};current=1;assert.throws(Test262Error,apply,'check');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatchReject.Controls

#print axioms JsProof.Test262.RegExpMatchReject.Controls.bad_constructor
#print axioms JsProof.Test262.RegExpMatchReject.Controls.bad_receiver

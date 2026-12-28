import Test262RegExpFlagError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFlagError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem get_match : checked r#"function OuterError(){}var box={get flags(){throw new OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.throws(OuterError,function(){RegExp.prototype[Symbol.match].call(box);},'caught');"# = some true := by kernel_rfl

theorem get_replace : checked r#"function OuterError(){}var box={get flags(){throw new OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.throws(OuterError,function(){RegExp.prototype[Symbol.replace].call(box);},'caught');"# = some true := by kernel_rfl

theorem get_wrong : checked r#"function OuterError(){}var box={get flags(){throw new OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.replace].call(box);},'caught');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFlagError.Controls

#print axioms JsProof.Test262.RegExpFlagError.Controls.get_match
#print axioms JsProof.Test262.RegExpFlagError.Controls.get_replace
#print axioms JsProof.Test262.RegExpFlagError.Controls.get_wrong

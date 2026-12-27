import Test262RegExpExecError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpExecError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem exec_getter : checked r#"var stream=/./g[Symbol.matchAll]('sample');Object.defineProperty(RegExp.prototype,'exec',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){stream.next();});"# = some true := by kernel_rfl

theorem exec_method : checked r#"var stream=/./[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){throw new Test262Error();};assert.throws(Test262Error,function(){stream.next();});"# = some true := by kernel_rfl

theorem exec_invalid : checked r#"var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){return 3;};assert.throws(TypeError,function(){stream.next();});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpExecError.Controls

#print axioms JsProof.Test262.RegExpExecError.Controls.exec_getter
#print axioms JsProof.Test262.RegExpExecError.Controls.exec_method
#print axioms JsProof.Test262.RegExpExecError.Controls.exec_invalid

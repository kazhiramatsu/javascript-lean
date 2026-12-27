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

theorem bad_single : checked r#"var stream=/./[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){return {get '0'(){throw new Test262Error();}};};assert.throws(Test262Error,function(){stream.next();});"# = some false := by kernel_rfl

theorem bad_nonempty : checked r#"var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){this.lastIndex={valueOf:function(){throw new Test262Error();}};return ['a'];};assert.throws(Test262Error,function(){stream.next();});"# = some false := by kernel_rfl

theorem bad_constructor : checked r#"var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){throw new Test262Error();};assert.throws(TypeError,function(){stream.next();});"# = some false := by kernel_rfl

theorem bad_exhausted : checked r#"var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){return null;};assert.throws(Test262Error,function(){stream.next();});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpExecError.Controls

#print axioms JsProof.Test262.RegExpExecError.Controls.bad_single
#print axioms JsProof.Test262.RegExpExecError.Controls.bad_nonempty
#print axioms JsProof.Test262.RegExpExecError.Controls.bad_constructor
#print axioms JsProof.Test262.RegExpExecError.Controls.bad_exhausted

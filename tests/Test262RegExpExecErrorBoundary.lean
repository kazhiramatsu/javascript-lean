import Test262RegExpExecError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_return_line : accepted "var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){return\n{get '0'(){throw new Test262Error();}};};assert.throws(Test262Error,function(){stream.next();});" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){return {get '1'(){throw new Test262Error();}};};assert.throws(Test262Error,function(){stream.next();});" = false := by kernel_rfl

theorem excluded_wrong_index : accepted "var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){stream.lastIndex={valueOf:function(){throw new Test262Error();}};return [''];};assert.throws(Test262Error,function(){stream.next();});" = false := by kernel_rfl

theorem excluded_getter_target : accepted "var stream=/./g[Symbol.matchAll]('sample');Object.defineProperty(RegExp,'exec',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){stream.next();});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){throw new Test262Error();};assert.throws(Test262Error,function(){RegExp.next();});" = false := by kernel_rfl

theorem excluded_argument : accepted "var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){throw new Test262Error();};assert.throws(Test262Error,function(){stream.next(2);});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var stream=/./g[Symbol.matchAll]('sample');RegExp.prototype.exec=function(){throw new Test262Error();};assert.throws(Test262Error,function(){stream.next();}); stream.next();" = false := by kernel_rfl

end JsProof.Test262.RegExpExecError.Boundary

#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_return_line
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_wrong_index
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_getter_target
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpExecError.Boundary.excluded_trailing

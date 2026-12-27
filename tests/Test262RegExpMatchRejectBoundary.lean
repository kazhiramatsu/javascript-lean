import Test262RegExpMatchReject
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchReject.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_same_line : accepted "var r=/./;var o={};r.constructor=o;var apply=function(){r[Symbol.matchAll]('s');} o[Symbol.species]=0;assert.throws(TypeError,apply,'check');" = false := by kernel_rfl

theorem excluded_wrong_symbol : accepted "var r=/./;var o={};r.constructor=o;var apply=function(){r[Symbol.matchAll]('s');}\no[Symbol.match]=0;assert.throws(TypeError,apply,'check');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var r=/./;var o={};r.constructor=o;var Symbol=function(){r[Symbol.matchAll]('s');}\no[Symbol.species]=0;assert.throws(TypeError,Symbol,'check');" = false := by kernel_rfl

theorem excluded_unbound : accepted "var r=/./;var o={};r.constructor=q;var apply=function(){r[Symbol.matchAll]('s');}\no[Symbol.species]=0;assert.throws(TypeError,apply,'check');" = false := by kernel_rfl

theorem excluded_call : accepted "var r=/./;var o={};r.constructor=o;var apply=function(){r[Symbol.matchAll]('s');}\no[Symbol.species]=0;assert.throws(TypeError,other,'check');" = false := by kernel_rfl

theorem excluded_later : accepted "var r=/./;var o={};r.constructor=o;var apply=function(){r[Symbol.matchAll]('s');}\no[Symbol.species]=0;assert.throws(TypeError,apply,'check');apply();" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchReject.Boundary

#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_same_line
#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_call
#print axioms JsProof.Test262.RegExpMatchReject.Boundary.excluded_later

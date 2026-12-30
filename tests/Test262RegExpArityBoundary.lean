import Test262RegExpArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpArity.lexAll s | return false
  return (RegExpArity.parse ts).isSome

theorem excluded_alias : admitted r#"assert.sameValue(Ctor.length,2);"# = false := by kernel_rfl
theorem excluded_static_ctor : admitted r#"assert.sameValue(RegExp.constructor.length,2);"# = false := by kernel_rfl
theorem excluded_proxy : admitted r#"assert.sameValue(new Proxy(/a/,{}).constructor.length,2);"# = false := by kernel_rfl
theorem excluded_wrong_field : admitted r#"assert.sameValue(/abc/.test.length,2);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"assert.sameValue(/q/ss.constructor.length,2);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var RegExp=Object;assert.sameValue(RegExp.length,2);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_static_ctor
#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_proxy
#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpArity.Boundary.excluded_unbound

end JsProof.Test262.RegExpArity.Boundary

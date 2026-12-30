import Test262RegExpArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpArity.lexAll s | none
  let c ← RegExpArity.parse ts
  return RegExpArity.check c

theorem ordinary : checked r#"assert.sameValue(RegExp.length,1);"# = some false := by kernel_rfl
theorem inherited : checked r#"assert.sameValue(/bar/d.constructor.length,0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpArity.Wrong.ordinary
#print axioms JsProof.Test262.RegExpArity.Wrong.inherited

end JsProof.Test262.RegExpArity.Wrong

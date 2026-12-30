import Test262RegExpArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpArity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpArity.lexAll s | none
  let c ← RegExpArity.parse ts
  return RegExpArity.check c

theorem chain : checked r#"assert.sameValue(/sample/g.constructor.length,2);assert.sameValue(RegExp.length,2);assert.sameValue(RegExp("","iy").constructor.length,2);"# = some true := by kernel_rfl
theorem fresh : checked r#"assert.sameValue(/Z/v.constructor.length,2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpArity.Ordinary.chain
#print axioms JsProof.Test262.RegExpArity.Ordinary.fresh

end JsProof.Test262.RegExpArity.Ordinary

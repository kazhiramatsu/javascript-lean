import Test262RegExpStickyChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStickyChain.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpStickyChain.lexAll s | none
  let c ← RegExpStickyChain.parse ts
  return RegExpStickyChain.check c

theorem stale : checked r#"var a="gh";var x=new RegExp("g","y");x.test(a);assert.sameValue(x.lastIndex,1);var b=a.replace(x,"q");assert.sameValue(b,"gh");assert.sameValue(x.lastIndex,1);"# = some false := by kernel_rfl
theorem scan : checked r#"var r=/z/y;r.lastIndex=0;assert.sameValue("Az".replace(r,"R"),"AR");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpStickyChain.Wrong.stale
#print axioms JsProof.Test262.RegExpStickyChain.Wrong.scan

end JsProof.Test262.RegExpStickyChain.Wrong

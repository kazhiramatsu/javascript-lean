import Test262RegExpStickyChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStickyChain.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpStickyChain.lexAll s | none
  let c ← RegExpStickyChain.parse ts
  return RegExpStickyChain.check c

theorem coerce : checked r#"var q=/Z/y;q.lastIndex={};assert.sameValue("Z9".replace(q,"P"),"P9");q.lastIndex="1";assert.sameValue("XZ".replace(q,"K"),"XK");"# = some true := by kernel_rfl
theorem cursor : checked r#"var a="ff2";var x=new RegExp("f","y");x.test(a);assert.sameValue(x.lastIndex,1);var b=a.replace(x,"q");assert.sameValue(b,"fq2");assert.sameValue(x.lastIndex,2);b=a.replace(x,"w");assert.sameValue(b,"ff2");assert.sameValue(x.lastIndex,0);"# = some true := by kernel_rfl
theorem negative : checked r#"var e=/ab/y;e.lastIndex=-8;assert.sameValue("abc".replace(e,"W"),"Wc");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpStickyChain.Ordinary.coerce
#print axioms JsProof.Test262.RegExpStickyChain.Ordinary.cursor
#print axioms JsProof.Test262.RegExpStickyChain.Ordinary.negative

end JsProof.Test262.RegExpStickyChain.Ordinary

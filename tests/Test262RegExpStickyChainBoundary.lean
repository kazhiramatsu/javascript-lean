import Test262RegExpStickyChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpStickyChain.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpStickyChain.lexAll s | return false
  return (RegExpStickyChain.parse ts).isSome

theorem excluded_nonsticky : admitted r#"var r=/z/g;r.lastIndex=0;assert.sameValue("Az".replace(r,"R"),"AR");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var q="tt";var x=new RegExp("t","y");x.test(q);assert.sameValue(x.lastIndex,1);var q=q.replace(x,"f");assert.sameValue(q,"tf");assert.sameValue(x.lastIndex,2);"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var q=/m/y;p.lastIndex=1;assert.sameValue("xm".replace(q,"N"),"xN");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert=/m/y;assert.lastIndex=1;assert.sameValue("xm".replace(assert,"N"),"xN");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpStickyChain.Boundary.excluded_nonsticky
#print axioms JsProof.Test262.RegExpStickyChain.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpStickyChain.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpStickyChain.Boundary.excluded_shadow

end JsProof.Test262.RegExpStickyChain.Boundary

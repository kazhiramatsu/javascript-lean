import Test262RegExpNegativeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNegativeIndex.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNegativeIndex.lexAll s | none
  let c ← RegExpNegativeIndex.parse ts
  return RegExpNegativeIndex.check c

theorem signed : checked r#"var pattern=/mn/gi; var string='0MNz'; var indices=[-0,-7, -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),-Number.MAX_VALUE,]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = some true := by kernel_rfl
theorem sticky : checked r#"var pattern=/p/y; var string='pq'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,0);assert.sameValue(result.length,1); assert.sameValue(result[0],'p');assert.sameValue(pattern.lastIndex,1); }"# = some true := by kernel_rfl
theorem literal : checked r#"var pattern=/mn/g; var string='xmn'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'mn');assert.sameValue(pattern.lastIndex,3); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpNegativeIndex.Ordinary.signed
#print axioms JsProof.Test262.RegExpNegativeIndex.Ordinary.sticky
#print axioms JsProof.Test262.RegExpNegativeIndex.Ordinary.literal

end JsProof.Test262.RegExpNegativeIndex.Ordinary

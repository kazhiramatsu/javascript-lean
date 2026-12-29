import Test262IteratorPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorPower.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorPower.lexAll s | none
  let c ← IteratorPower.parse ts
  return IteratorPower.check c

theorem two_pairs : checked "const src=[1,2,3].values()\r\nconst pair=[];for (const y of src.map(base=>base**2)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],1);assert.sameValue(pair[1],2);assert.sameValue(pair[2],9);assert.sameValue(pair[3],undefined);" = some true := by kernel_rfl
theorem cube : checked r#"const src=[2,4,5].values();const pair=[];for (const y of src.map(base=>base**3)){const rest=src.next();pair.push(y,rest.value);}assert.sameValue(pair[0],8);assert.sameValue(pair[1],4);assert.sameValue(pair[2],125);assert.sameValue(pair[3],undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorPower.Ordinary.two_pairs
#print axioms JsProof.Test262.IteratorPower.Ordinary.cube

end JsProof.Test262.IteratorPower.Ordinary

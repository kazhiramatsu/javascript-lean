import Test262IteratorPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorPass.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorPass.lexAll s | none
  let c ← IteratorPass.parse ts
  return IteratorPass.check c

theorem wrong_item : checked r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let x of [false,9,Symbol('x'),]){assert.sameValue(make(x).next(),false);}"# = some false := by kernel_rfl
theorem wrong_number : checked r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let x of [false,9,Symbol('x'),]){assert.sameValue(make(x).next(),10);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorPass.Wrong.wrong_item
#print axioms JsProof.Test262.IteratorPass.Wrong.wrong_number

end JsProof.Test262.IteratorPass.Wrong

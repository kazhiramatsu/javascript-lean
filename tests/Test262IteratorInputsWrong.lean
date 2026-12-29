import Test262IteratorInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInputs.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInputs.lexAll s | none
  let c ← IteratorInputs.parse ts
  return IteratorInputs.check c

theorem wrong_seed : checked r#"const combine=(l,r)=>0;const seq=[].values();assert.sameValue(seq.reduce(combine,4),3);"# = some false := by kernel_rfl
theorem wrong_empty : checked r#"const test=item=>item;const source=[].values();assert.sameValue(source.every(test),false);"# = some false := by kernel_rfl
theorem unexpected_deferred : checked r#"const cb=arg=>arg;assert.throws(TypeError,()=>Iterator.prototype.map.call({next:0},cb));"# = some false := by kernel_rfl
theorem unexpected_bound : checked r#"const cb=x=>x;const seq=[].values();assert.throws(TypeError,Iterator.prototype.find.bind(seq,cb));"# = some false := by kernel_rfl
theorem unexpected_later : checked r#"const it=[].values();assert.throws(TypeError,()=>it.reduce((a,b)=>0,undefined));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInputs.Wrong.wrong_seed
#print axioms JsProof.Test262.IteratorInputs.Wrong.wrong_empty
#print axioms JsProof.Test262.IteratorInputs.Wrong.unexpected_deferred
#print axioms JsProof.Test262.IteratorInputs.Wrong.unexpected_bound
#print axioms JsProof.Test262.IteratorInputs.Wrong.unexpected_later

end JsProof.Test262.IteratorInputs.Wrong

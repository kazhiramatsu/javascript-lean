import Test262IteratorConsumer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorConsumer.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorConsumer.lexAll s | none
  let c ← IteratorConsumer.parse ts
  return IteratorConsumer.check c

theorem early_map : checked r#"const make=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(RangeError,()=>make(7).map(echo).next());"# = some false := by kernel_rfl
theorem bad_second : checked r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(null);assert.throws(TypeError,()=>item.reduce(join));item=new Source(0);assert.throws(RangeError,()=>item.reduce(join));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorConsumer.Wrong.early_map
#print axioms JsProof.Test262.IteratorConsumer.Wrong.bad_second

end JsProof.Test262.IteratorConsumer.Wrong

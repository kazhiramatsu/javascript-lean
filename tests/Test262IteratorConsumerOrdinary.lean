import Test262IteratorConsumer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorConsumer.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorConsumer.lexAll s | none
  let c ← IteratorConsumer.parse ts
  return IteratorConsumer.check c

theorem mapped_symbol : checked r#"const make=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(Symbol('ok')).map(echo).next());"# = some true := by kernel_rfl
theorem reduced_number : checked r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(27);assert.throws(TypeError,()=>item.reduce(join));"# = some true := by kernel_rfl
theorem reassigned : checked r#"class Source extends Iterator{constructor(q){super();this.value=q;}next(){return this.value;}}const join=(a,b)=>a+b;let item=new Source(false);assert.throws(TypeError,()=>item.reduce(join));item=new Source(3);assert.throws(TypeError,()=>item.reduce(join));item=new Source(Symbol('ok'));assert.throws(TypeError,()=>item.reduce(join));"# = some true := by kernel_rfl
theorem captured : checked r#"const make=k=>Object.setPrototypeOf({next:()=>k,},Iterator.prototype);const echo=p=>p;assert.throws(TypeError,()=>make(true).map(echo).next());assert.throws(TypeError,()=>make(null).map(echo).next());"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorConsumer.Ordinary.mapped_symbol
#print axioms JsProof.Test262.IteratorConsumer.Ordinary.reduced_number
#print axioms JsProof.Test262.IteratorConsumer.Ordinary.reassigned
#print axioms JsProof.Test262.IteratorConsumer.Ordinary.captured

end JsProof.Test262.IteratorConsumer.Ordinary

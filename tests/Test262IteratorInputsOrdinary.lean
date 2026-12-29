import Test262IteratorInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInputs.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorInputs.lexAll s | none
  let c ← IteratorInputs.parse ts
  return IteratorInputs.check c

theorem bound_invalid : checked r#"const cb=z=>z;assert.throws(TypeError,Iterator.prototype.find.bind({next:3},cb));"# = some true := by kernel_rfl
theorem derived_invalid : checked r#"class Seq extends Iterator{next(){return {done:false,value:0};}}const it=new Seq();assert.throws(TypeError,()=>it.every(Symbol('do not call')));"# = some true := by kernel_rfl
theorem deferred_call : checked r#"Iterator.prototype.map.call([],v=>v);"# = some true := by kernel_rfl
theorem failed_argument : checked r#"const convert=k=>k;assert.throws(TypeError,()=>Iterator.prototype.map.call(new Symbol('early'),convert));"# = some true := by kernel_rfl
theorem bad_method : checked r#"assert.throws(TypeError,()=>Iterator.prototype.map({}));assert.throws(TypeError,()=>[].values().map());"# = some true := by kernel_rfl
theorem repeated_seed : checked r#"const step=(a,b)=>a+b;const it=[].values();assert.sameValue(it.reduce(step,3),3);assert.sameValue(it.reduce(step,5),5);"# = some true := by kernel_rfl
theorem no_seed : checked r#"const seq=[].values();assert.throws(TypeError,()=>seq.reduce((x,y)=>x+y));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorInputs.Ordinary.bound_invalid
#print axioms JsProof.Test262.IteratorInputs.Ordinary.derived_invalid
#print axioms JsProof.Test262.IteratorInputs.Ordinary.deferred_call
#print axioms JsProof.Test262.IteratorInputs.Ordinary.failed_argument
#print axioms JsProof.Test262.IteratorInputs.Ordinary.bad_method
#print axioms JsProof.Test262.IteratorInputs.Ordinary.repeated_seed
#print axioms JsProof.Test262.IteratorInputs.Ordinary.no_seed

end JsProof.Test262.IteratorInputs.Ordinary

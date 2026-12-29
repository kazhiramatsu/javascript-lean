import Test262IteratorBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorBinding.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorBinding.lexAll s | none
  let c ← IteratorBinding.parse ts
  return IteratorBinding.check c

theorem bound_entry : checked r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(TypeError,run(27));run([]);}"# = some true := by kernel_rfl
theorem only_bind : checked r#"const a=[next=>Iterator.prototype.flatMap.bind({next},u=>[u]),];for(const run of a){run(false);run({});run(Symbol('s'));}"# = some true := by kernel_rfl
theorem both_receivers : checked r#"const a=[(x,y)=>x.map(y),];for(const run of a){assert.throws(TypeError,()=>run([].values(),Symbol()));assert.throws(TypeError,()=>run(Iterator.prototype,{}));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorBinding.Ordinary.bound_entry
#print axioms JsProof.Test262.IteratorBinding.Ordinary.only_bind
#print axioms JsProof.Test262.IteratorBinding.Ordinary.both_receivers

end JsProof.Test262.IteratorBinding.Ordinary

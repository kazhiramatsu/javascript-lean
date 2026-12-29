import Test262IteratorBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorBinding.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorBinding.lexAll s | none
  let c ← IteratorBinding.parse ts
  return IteratorBinding.check c

theorem object_called : checked r#"const a=[x=>Iterator.prototype.take.bind(x,2),];for(const run of a){assert.throws(TypeError,run({}));}"# = some false := by kernel_rfl
theorem next_call : checked r#"const a=[next=>Iterator.prototype.flatMap.bind({next},u=>[u]),];for(const run of a){assert.throws(TypeError,run(false));run({});run(Symbol('s'));}"# = some false := by kernel_rfl
theorem exception : checked r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(RangeError,run(27));run([]);}"# = some false := by kernel_rfl
theorem invalid_function : checked r#"const a=[(x,y)=>x.map(y),];for(const run of a){assert.throws(RangeError,()=>run([].values(),Symbol()));assert.throws(TypeError,()=>run(Iterator.prototype,{}));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorBinding.Wrong.object_called
#print axioms JsProof.Test262.IteratorBinding.Wrong.next_call
#print axioms JsProof.Test262.IteratorBinding.Wrong.exception
#print axioms JsProof.Test262.IteratorBinding.Wrong.invalid_function

end JsProof.Test262.IteratorBinding.Wrong

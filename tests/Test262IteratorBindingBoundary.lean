import Test262IteratorBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorBinding.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorBinding.lexAll s | return false
  return (IteratorBinding.parse ts).isSome

theorem excluded_wrong_name : admitted r#"const a=[arg=>Iterator.prototype.flatMap.bind({next},u=>[u]),];for(const run of a){run(false);run({});run(Symbol('s'));}"# = false := by kernel_rfl
theorem excluded_wrong_method : admitted r#"const a=[next=>Iterator.prototype.reduce.bind({next},u=>[u]),];for(const run of a){run(false);run({});run(Symbol('s'));}"# = false := by kernel_rfl
theorem excluded_bad_forward : admitted r#"const a=[v=>Iterator.prototype.drop.bind(x,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(TypeError,run(27));run([]);}"# = false := by kernel_rfl
theorem excluded_anonymous : admitted r#"const a=[(x,y)=>y.map(x),];for(const run of a){assert.throws(TypeError,()=>run([].values(),Symbol()));assert.throws(TypeError,()=>run(Iterator.prototype,{}));}"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"const a=[v=>Iterator.prototype.take.bind(v,2),(x,y)=>x.filter(y),];for(const run of a){run(false);}"# = false := by kernel_rfl
theorem excluded_late : admitted r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(TypeError,()=>run(27));run([]);}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(TypeError,run(27));run([]);}run(1);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const a of a){assert.throws(TypeError,run(27));run([]);}"# = false := by kernel_rfl
theorem excluded_arity : admitted r#"const a=[v=>Iterator.prototype.drop.bind(v,0),v=>Iterator.prototype.filter.bind(v,n=>n),];for(const run of a){assert.throws(TypeError,run(27));run(0,1);}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"const a=[next
=>Iterator.prototype.flatMap.bind({next},u=>[u]),];for(const run of a){run(false);run({});run(Symbol('s'));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_wrong_method
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_bad_forward
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_anonymous
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_mixed
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_late
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_extra
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_arity
#print axioms JsProof.Test262.IteratorBinding.Boundary.excluded_line

end JsProof.Test262.IteratorBinding.Boundary

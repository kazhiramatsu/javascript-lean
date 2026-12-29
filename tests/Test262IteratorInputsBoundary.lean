import Test262IteratorInputs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorInputs.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorInputs.lexAll s | return false
  return (IteratorInputs.parse ts).isSome

theorem excluded_shadow : admitted r#"const Iterator=x=>x;assert.throws(TypeError,Iterator.prototype.find.bind({},Iterator));"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"const call=x
=>x;assert.throws(TypeError,Iterator.prototype.some.bind({},call));"# = false := by kernel_rfl
theorem excluded_arrow_comment : admitted r#"assert.throws(TypeError,()/*
*/=>[].values().map({}));"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const step=x=>x;const step=[].values();assert.throws(TypeError,()=>step.reduce(step));"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"const fn=x=>x;assert.throws(TypeError,Iterator.prototype.find.bind({},other));"# = false := by kernel_rfl
theorem excluded_bound_too_early : admitted r#"assert.throws(TypeError,()=>Iterator.prototype.find.bind({},1));"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"class Seq extends Iterator{next(){return
{done:false,value:0};}}const it=new Seq();assert.throws(TypeError,()=>it.find());"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"Iterator.prototype.map.call([],x=>x);more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_arrow_comment
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_bound_too_early
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_return_line
#print axioms JsProof.Test262.IteratorInputs.Boundary.excluded_tail

end JsProof.Test262.IteratorInputs.Boundary

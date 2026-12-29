import Test262IteratorPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorPass.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorPass.lexAll s | none
  let c ← IteratorPass.parse ts
  return IteratorPass.check c

theorem symbol_and_scalar : checked r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let x of [false,9,Symbol('x'),]){assert.sameValue(make(x).next(),x);}"# = some true := by kernel_rfl
theorem both_methods : checked r#"class Numbers{next(){return {done:false,value:3,};}}const other=Iterator.from(new Numbers()).next;assert.throws(TypeError,()=>other.call({}));assert.throws(TypeError,()=>other.call(Object(3)));const quit=Iterator.from(new Numbers()).return;assert.throws(TypeError,()=>quit.call({}));assert.throws(TypeError,()=>quit.call(Object(3)));"# = some true := by kernel_rfl
theorem empty_string : checked r#"const make=(saved)=>Iterator.from({next:()=>saved,});for(let x of ['']){assert.sameValue(make(x).next(),x);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorPass.Ordinary.symbol_and_scalar
#print axioms JsProof.Test262.IteratorPass.Ordinary.both_methods
#print axioms JsProof.Test262.IteratorPass.Ordinary.empty_string

end JsProof.Test262.IteratorPass.Ordinary

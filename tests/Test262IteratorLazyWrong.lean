import Test262IteratorLazy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLazy.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorLazy.lexAll s | none
  let c ← IteratorLazy.parse ts
  return IteratorLazy.check c

theorem wrong_post : checked r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>o.map(n=>n)];for(const op of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,true);}"# = some false := by kernel_rfl
theorem wrong_class : checked r#"class Failure extends Error{}class Item extends Iterator{next(){throw new Failure();}closed=false;return(){this.closed=true;return {done:true};}}const q=new Item();const run=[x=>x.take(3),x=>x.flatMap(z=>[z])];for(const op of run){assert.sameValue(q.closed,false);assert.throws(TypeError,()=>op(q).next());assert.sameValue(q.closed,false);}"# = some false := by kernel_rfl
theorem wrong_pre : checked r#"class Failure extends Error{}class Item extends Iterator{next(){return {get value(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Item();const run=[it=>it.filter(z=>true)];for(const op of run){assert.sameValue(q.closed,true);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = some false := by kernel_rfl
theorem take_zero : checked r#"class Item extends Iterator{next(v){return v;}closed=false;return(){this.closed=true;return {done:true};}}const run=[s=>s.take(0)];for(const op of run){for(const k of [7,Symbol(),false]){const q=new Item();assert.sameValue(q.closed,false);assert.throws(TypeError,()=>op(q).next(k));assert.sameValue(q.closed,false);}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLazy.Wrong.wrong_post
#print axioms JsProof.Test262.IteratorLazy.Wrong.wrong_class
#print axioms JsProof.Test262.IteratorLazy.Wrong.wrong_pre
#print axioms JsProof.Test262.IteratorLazy.Wrong.take_zero

end JsProof.Test262.IteratorLazy.Wrong

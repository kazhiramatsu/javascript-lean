import Test262IteratorLazy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLazy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorLazy.lexAll s | return false
  return (IteratorLazy.parse ts).isSome

theorem excluded_unbound : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>it.map(n=>n)];for(const op of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_invalid_method : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>o.reduce(n=>n)];for(const op of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_wrong_lexical : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>o.map(n=>m)];for(const op of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){throw new Failure();}closed=false;return(){this.closed=true;return {done:true};}}const q=new Item();const run=[x=>x.take(3),x=>x.flatMap(z
=>[z])];for(const op of run){assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return
{get value(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const q=new Item();const run=[it=>it.filter(z=>true)];for(const op of run){assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>o.map(n=>n)];for(const run of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_missing_actual : admitted r#"class Item extends Iterator{next(v){return v;}closed=false;return(){this.closed=true;return {done:true};}}const run=[s=>s.take(2)];for(const op of run){for(const k of [7,Symbol(),false]){const q=new Item();assert.sameValue(q.closed,false);assert.throws(TypeError,()=>op(q).next());assert.sameValue(q.closed,false);}}"# = false := by kernel_rfl
theorem excluded_missing_new : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get value(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const q=Item();const run=[it=>it.filter(z=>true)];for(const op of run){assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"class Failure extends Error{}class Item extends Iterator{next(){return {get done(){throw new Failure();}};}closed=false;return(){this.closed=true;return {done:true};}}const run=[o=>o.drop(0),o=>o.map(n=>n)];for(const op of run){const q=new Item();assert.sameValue(q.closed,false);assert.throws(Failure,()=>op(q).next());assert.sameValue(q.closed,false);}new Item();"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"class Item extends Iterator{next(v){return v;}closed=false;return(){this.closed=true;return {done:true};}}const run=[s=>s.take(2)];for(const op of run){for(const k of []){const q=new Item();assert.sameValue(q.closed,false);assert.throws(TypeError,()=>op(q).next(k));assert.sameValue(q.closed,false);}}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_invalid_method
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_wrong_lexical
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_asi
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_missing_actual
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_missing_new
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_extra
#print axioms JsProof.Test262.IteratorLazy.Boundary.excluded_empty

end JsProof.Test262.IteratorLazy.Boundary

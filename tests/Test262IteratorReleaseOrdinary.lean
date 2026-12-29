import Test262IteratorRelease
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRelease.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRelease.lexAll s | none
  let c ← IteratorRelease.parse ts
  return IteratorRelease.check c

theorem count_once : checked r#"class Src extends Iterator{next(){return {done:false,value:7};}closeCount=0;return(value){this.closeCount++;return {done:true,value};}}const acts=[q=>q.flatMap(x=>[x]),];for(const step of acts){const q=new Src();const h=step(q);h.next();assert.sameValue(q.closeCount,0);h.return();assert.sameValue(q.closeCount,1);h.return();assert.sameValue(q.closeCount,1);}"# = some true := by kernel_rfl
theorem callback_abrupt : checked r#"class XErr extends Error{}class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}function boom(){throw new XErr();}const acts=[q=>q.filter(boom),];for(const step of acts){const q=new Src();assert.sameValue(q.closed,false);assert.throws(XErr,()=>step(q).next());assert.sameValue(q.closed,true);}"# = some true := by kernel_rfl
theorem close_start : checked r#"class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}const acts=[x=>x.map(j=>j),];for(const step of acts){const q=new Src();const h=step(q);assert.sameValue(q.closed,false);const res=h.return(42);assert.sameValue(q.closed,true);assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);}"# = some true := by kernel_rfl
theorem early_count : checked r#"class Src extends Iterator{next(){return {done:false,value:7};}closeCount=0;return(value){this.closeCount++;return {done:true,value};}}const acts=[x=>x.take(2),];for(const step of acts){const q=new Src();const h=step(q);assert.sameValue(q.closeCount,0);h.return();assert.sameValue(q.closeCount,1);h.return();assert.sameValue(q.closeCount,1);}"# = some true := by kernel_rfl
theorem default_param : checked r#"class Stream extends Iterator{next(value='saved'){assert.sameValue(arguments.length,0);return {done:false,value};}}const ops=[x=>x.drop(0)];for(const use of ops){const obj=new Stream();const q=use(obj);q.next();let r=q.next('new');assert.sameValue(r.done,false);assert.sameValue(r.value,'saved');}"# = some true := by kernel_rfl
theorem discard_done : checked r#"class Fin extends Iterator{next(){return {done:true,value:27};}}const list=[x=>x.take(2)];for(const op of list){const h=op(new Fin());const r=h.next();assert.sameValue(r.done,true);assert.sameValue(r.value,undefined);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorRelease.Ordinary.count_once
#print axioms JsProof.Test262.IteratorRelease.Ordinary.callback_abrupt
#print axioms JsProof.Test262.IteratorRelease.Ordinary.close_start
#print axioms JsProof.Test262.IteratorRelease.Ordinary.early_count
#print axioms JsProof.Test262.IteratorRelease.Ordinary.default_param
#print axioms JsProof.Test262.IteratorRelease.Ordinary.discard_done

end JsProof.Test262.IteratorRelease.Ordinary

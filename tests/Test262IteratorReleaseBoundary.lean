import Test262IteratorRelease
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRelease.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorRelease.lexAll s | return false
  return (IteratorRelease.parse ts).isSome

theorem excluded_unbound : admitted r#"class XErr extends Error{}class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}function boom(){throw new XErr();}const acts=[q=>q.filter(missing),];for(const step of acts){const q=new Src();assert.sameValue(q.closed,false);assert.throws(XErr,()=>step(q).next());assert.sameValue(q.closed,true);}"# = false := by kernel_rfl
theorem excluded_wrong_source : admitted r#"class XErr extends Error{}class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}function boom(){throw new XErr();}const acts=[q=>q.filter(boom),];for(const step of acts){const q=new Src();assert.sameValue(q.closed,false);assert.throws(XErr,()=>step(unknown).next());assert.sameValue(q.closed,true);}"# = false := by kernel_rfl
theorem excluded_same_name : admitted r#"class XErr extends Error{}class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(){this.closed=true;return {done:true};}}function boom(){throw new XErr();}const acts=[boom=>boom.filter(boom),];for(const step of acts){const q=new Src();assert.sameValue(q.closed,false);assert.throws(XErr,()=>step(q).next());assert.sameValue(q.closed,true);}"# = false := by kernel_rfl
theorem excluded_wrong_field : admitted r#"class Src extends Iterator{next(){return {done:false,value:7};}closeCount=0;return(value){this.closed++;return {done:true,value};}}const acts=[q=>q.flatMap(x=>[x]),];for(const step of acts){const q=new Src();const h=step(q);h.next();assert.sameValue(q.closeCount,0);h.return();assert.sameValue(q.closeCount,1);h.return();assert.sameValue(q.closeCount,1);}"# = false := by kernel_rfl
theorem excluded_no_return : admitted r#"class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;}}const acts=[x=>x.map(j=>j),];for(const step of acts){const q=new Src();const h=step(q);assert.sameValue(q.closed,false);const res=h.return(42);assert.sameValue(q.closed,true);assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"class Src extends Iterator{next(){return
{done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}const acts=[x=>x.map(j=>j),];for(const step of acts){const q=new Src();const h=step(q);assert.sameValue(q.closed,false);const res=h.return(42);assert.sameValue(q.closed,true);assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);}"# = false := by kernel_rfl
theorem excluded_result : admitted r#"class Stream extends Iterator{next(value='saved'){assert.sameValue(arguments.length,0);return {done:false,value};}}const ops=[x=>x.drop(0)];for(const use of ops){const obj=new Stream();const q=use(obj);q.next();let r=q.next('new');assert.sameValue(q.done,false);assert.sameValue(r.value,'saved');}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"class Fin extends Iterator{next(){return {done:true,value:27};}}const list=[];for(const op of list){const h=op(new Fin());const r=h.next();assert.sameValue(r.done,true);assert.sameValue(r.value,undefined);}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"class Src extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}const acts=[x=>x.map(j=>j),];for(const step of acts){const q=new Src();const h=step(q);assert.sameValue(q.closed,false);const h=h.return(42);assert.sameValue(q.closed,true);assert.sameValue(res.done,true);assert.sameValue(res.value,undefined);}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"class Fin extends Iterator{next(){return {done:true,value:27};}}const list=[x=>x.take(2)];for(const op of list){const h=op(new Fin());const r=h.next();assert.sameValue(r.done,true);assert.sameValue(r.value,undefined);}new Fin();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_same_name
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_wrong_field
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_no_return
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_line
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_result
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_empty
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorRelease.Boundary.excluded_extra

end JsProof.Test262.IteratorRelease.Boundary

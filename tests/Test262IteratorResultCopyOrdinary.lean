import Test262IteratorResultCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorResultCopy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorResultCopy.lexAll s | none
  let c ← IteratorResultCopy.parse ts
  return IteratorResultCopy.check c

theorem fresh_result : checked r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = some true := by kernel_rfl
theorem empty_pair : checked r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,b]){const z=f(t).next();assert.sameValue(z.done,true);assert.sameValue(z.value,undefined);}}"# = some true := by kernel_rfl
theorem flat : checked r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.flatMap(z=>[z]),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = some true := by kernel_rfl
theorem finished : checked r#"const record={done:true,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.filter(x=>true),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorResultCopy.Ordinary.fresh_result
#print axioms JsProof.Test262.IteratorResultCopy.Ordinary.empty_pair
#print axioms JsProof.Test262.IteratorResultCopy.Ordinary.flat
#print axioms JsProof.Test262.IteratorResultCopy.Ordinary.finished

end JsProof.Test262.IteratorResultCopy.Ordinary

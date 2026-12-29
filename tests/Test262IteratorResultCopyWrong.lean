import Test262IteratorResultCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorResultCopy.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorResultCopy.lexAll s | none
  let c ← IteratorResultCopy.parse ts
  return IteratorResultCopy.check c

theorem copied : checked r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,true);assert.sameValue(z.testProperty,undefined);}"# = some false := by kernel_rfl
theorem kept_field : checked r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,'ok');}"# = some false := by kernel_rfl
theorem incorrect_done : checked r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,b]){const z=f(t).next();assert.sameValue(z.done,false);assert.sameValue(z.value,undefined);}}"# = some false := by kernel_rfl
theorem incorrect_value : checked r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,b]){const z=f(t).next();assert.sameValue(z.done,true);assert.sameValue(z.value,null);}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorResultCopy.Wrong.copied
#print axioms JsProof.Test262.IteratorResultCopy.Wrong.kept_field
#print axioms JsProof.Test262.IteratorResultCopy.Wrong.incorrect_done
#print axioms JsProof.Test262.IteratorResultCopy.Wrong.incorrect_value

end JsProof.Test262.IteratorResultCopy.Wrong

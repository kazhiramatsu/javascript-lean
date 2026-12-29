import Test262IteratorResultCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorResultCopy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorResultCopy.lexAll s | return false
  return (IteratorResultCopy.parse ts).isSome

theorem excluded_shadow : admitted r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const record=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_same_source : admitted r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return other;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_missing_name : admitted r#"const record={done:false,value:7,anotherProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_bad_reference : admitted r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(record);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_strict_token : admitted r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z===record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_wrong_array : admitted r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,a]){const z=f(t).next();assert.sameValue(z.done,true);assert.sameValue(z.value,undefined);}}"# = false := by kernel_rfl
theorem excluded_other_next : admitted r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,b]){const z=t.next();assert.sameValue(z.done,true);assert.sameValue(z.value,undefined);}}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const record={done:false,value:7,testProperty:'ok'};class R extends Iterator{next(){return
record;}}const list=[it=>it.map(x=>x),];for(const f of list){const a=new R();const b=f(a);const z=b.next();assert.sameValue(z==record,false);assert.sameValue(z.testProperty,undefined);}"# = false := by kernel_rfl
theorem excluded_dangling : admitted r#"class E extends Iterator{next(){return {done:true};}}const a=new E();const b=[].values();const list=[it=>it.map(x=>x),];for(const f of list){for(const t of [a,b]){const z=f(t).next();assert.sameValue(z.done,true);assert.sameValue(z.value,undefined);}}a.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_same_source
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_missing_name
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_bad_reference
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_strict_token
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_wrong_array
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_other_next
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorResultCopy.Boundary.excluded_dangling

end JsProof.Test262.IteratorResultCopy.Boundary

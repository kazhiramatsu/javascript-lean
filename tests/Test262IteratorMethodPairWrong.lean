import Test262IteratorMethodPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodPair.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodPair.lexAll s | none
  let c ← IteratorMethodPair.parse ts
  return IteratorMethodPair.check c

theorem independent : checked r#"class C extends Iterator{value=1;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,1);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,1);}}"# = some false := by kernel_rfl
theorem prefix_seen : checked r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,5);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,6);}}"# = some false := by kernel_rfl
theorem exhausted : checked r#"class C extends Iterator{value=2;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.take(1)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,2);let z=pass(l.next());assert.sameValue(z.done,false);assert.sameValue(z.value,3);}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodPair.Wrong.independent
#print axioms JsProof.Test262.IteratorMethodPair.Wrong.prefix_seen
#print axioms JsProof.Test262.IteratorMethodPair.Wrong.exhausted

end JsProof.Test262.IteratorMethodPair.Wrong

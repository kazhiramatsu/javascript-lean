import Test262IteratorMethodPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodPair.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodPair.lexAll s | none
  let c ← IteratorMethodPair.parse ts
  return IteratorMethodPair.check c

theorem increment : checked r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = some true := by kernel_rfl
theorem limits : checked r#"class C extends Iterator{value=0;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.take(1)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(r.next());assert.sameValue(y.done,false);assert.sameValue(y.value,0);let z=pass(r.next());assert.sameValue(z.done,true);assert.sameValue(z.value,undefined);}}"# = some true := by kernel_rfl
theorem dropped : checked r#"class C extends Iterator{value=5;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.drop(1)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,6);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,8);}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodPair.Ordinary.increment
#print axioms JsProof.Test262.IteratorMethodPair.Ordinary.limits
#print axioms JsProof.Test262.IteratorMethodPair.Ordinary.dropped

end JsProof.Test262.IteratorMethodPair.Ordinary

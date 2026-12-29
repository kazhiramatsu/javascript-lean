import Test262IteratorMethodPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodPair.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorMethodPair.lexAll s | return false
  return (IteratorMethodPair.parse ts).isSome

theorem excluded_prefix_update : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:++this.value};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value
++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_read_other : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:other.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(x.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_mutated : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return other;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_wrong_binding : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(y.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let l=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_lost_source : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(l);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"class C extends Iterator{value=4;next(){return {done:false,value:this.value++};}}function pass(z){return z;}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const l=a(x);const r=b(x);let y=pass(l.next());assert.sameValue(y.done,false);assert.sameValue(y.value,4);let z=pass(r.next());assert.sameValue(z.done,false);assert.sameValue(z.value,5);}}x.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_prefix_update
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_newline
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_read_other
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_receiver
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_mutated
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_lost_source
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_missing
#print axioms JsProof.Test262.IteratorMethodPair.Boundary.excluded_extra

end JsProof.Test262.IteratorMethodPair.Boundary

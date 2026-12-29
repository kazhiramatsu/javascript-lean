import Test262IteratorMethodChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodChain.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodChain.lexAll s | none
  let c ← IteratorMethodChain.parse ts
  return IteratorMethodChain.check c

theorem map_chain : checked r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = some true := by kernel_rfl
theorem default_kept : checked r#"class C extends Iterator{next(value='local'){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.filter(n=>true)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next('outer');assert.sameValue(y.done,false);assert.sameValue(y.value,'local');}}"# = some true := by kernel_rfl
theorem take_one : checked r#"class C extends Iterator{next(value=4){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.take(1)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(8);assert.sameValue(y.done,true);assert.sameValue(y.value,undefined);}}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodChain.Ordinary.map_chain
#print axioms JsProof.Test262.IteratorMethodChain.Ordinary.default_kept
#print axioms JsProof.Test262.IteratorMethodChain.Ordinary.take_one

end JsProof.Test262.IteratorMethodChain.Ordinary

import Test262IteratorMethodChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodChain.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorMethodChain.lexAll s | none
  let c ← IteratorMethodChain.parse ts
  return IteratorMethodChain.check c

theorem wrong_count : checked r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,1);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = some false := by kernel_rfl
theorem forwarded : checked r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,2);}}"# = some false := by kernel_rfl
theorem exhausted : checked r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.take(1)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodChain.Wrong.wrong_count
#print axioms JsProof.Test262.IteratorMethodChain.Wrong.forwarded
#print axioms JsProof.Test262.IteratorMethodChain.Wrong.exhausted

end JsProof.Test262.IteratorMethodChain.Wrong

import Test262IteratorMethodChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorMethodChain.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorMethodChain.lexAll s | return false
  return (IteratorMethodChain.parse ts).isSome

theorem excluded_reordered : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=b(a(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const x=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_missing_second : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_wrong_holder : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(x.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_wrong_target : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=x.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>z)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_bad_count : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(args.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return
{done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"class C extends Iterator{next(value=7){assert.sameValue(arguments.length,0);return {done:false,value};}}const fs=[it=>it.map(n=>n)];for(const a of fs){for(const b of fs){const x=new C();const link=a(b(x));link.next();let y=link.next(2);assert.sameValue(y.done,false);assert.sameValue(y.value,7);}}x.next();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_reordered
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_aliased
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_missing_second
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_wrong_holder
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_unbound
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_bad_count
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_line
#print axioms JsProof.Test262.IteratorMethodChain.Boundary.excluded_suffix

end JsProof.Test262.IteratorMethodChain.Boundary

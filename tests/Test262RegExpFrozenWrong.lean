import Test262RegExpFrozen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFrozen.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFrozen.lexAll s | none
  let c ← RegExpFrozen.parse ts
  return RegExpFrozen.check c

theorem initial_writable : checked r#"var x=/z/g;Object.freeze(x);var s="zz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,true);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some false := by kernel_rfl
theorem after_test : checked r#"var x=/z/y;Object.freeze(x);var s="a";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,true);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some false := by kernel_rfl
theorem after_exec : checked r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFrozen.Wrong.initial_writable
#print axioms JsProof.Test262.RegExpFrozen.Wrong.after_test
#print axioms JsProof.Test262.RegExpFrozen.Wrong.after_exec

end JsProof.Test262.RegExpFrozen.Wrong

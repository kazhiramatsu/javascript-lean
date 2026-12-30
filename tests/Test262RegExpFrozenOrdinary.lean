import Test262RegExpFrozen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFrozen.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFrozen.lexAll s | none
  let c ← RegExpFrozen.parse ts
  return RegExpFrozen.check c

theorem global_hit : checked r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some true := by kernel_rfl
theorem sticky_miss : checked r#"var x=/z/y;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some true := by kernel_rfl
theorem both_hit : checked r#"var x=/z/yg;Object.freeze(x);var s="z";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some true := by kernel_rfl
theorem global_miss : checked r#"var x=/z/g;Object.freeze(x);var s="";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFrozen.Ordinary.global_hit
#print axioms JsProof.Test262.RegExpFrozen.Ordinary.sticky_miss
#print axioms JsProof.Test262.RegExpFrozen.Ordinary.both_hit
#print axioms JsProof.Test262.RegExpFrozen.Ordinary.global_miss

end JsProof.Test262.RegExpFrozen.Ordinary

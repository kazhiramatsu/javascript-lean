import Test262RegExpFrozen
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFrozen.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFrozen.lexAll s | return false
  return (RegExpFrozen.parse ts).isSome

theorem excluded_stateless : admitted r#"var x=/z/;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_misspelled : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastindex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var x=/z/g;Object.freeze(y);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_switched : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_fresh : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>p.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_redeclared : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var s=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(t));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var x=/z/g;Object.freeze(x);var s="wz";var p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()
=>x.test(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);assert.throws(TypeError,()=>x.exec(s));p=Object.getOwnPropertyDescriptor(x,"lastIndex");assert.sameValue(p.writable,false);assert.sameValue(p.value,0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_stateless
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_misspelled
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_unrelated
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_switched
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_fresh
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_redeclared
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_changed
#print axioms JsProof.Test262.RegExpFrozen.Boundary.excluded_line

end JsProof.Test262.RegExpFrozen.Boundary

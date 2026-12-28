import Test262ReflectSetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectSetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ReflectSetter.lexAll s | return false
  return (ReflectSetter.parse ts).isSome

theorem excluded_postfix_line : admitted r#"var n=2
var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n
++;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,dst);assert.sameValue(n,3);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"var q;var rec={};Object.defineProperty(rec,"v",{set:function(){q=arguments;return
false;}});var out=Reflect.set(rec,"v",41);assert.sameValue(q[0],41);assert.sameValue(out,true);"# = false := by kernel_rfl
theorem excluded_no_asi : admitted r#"var n=2 var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n++;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,dst);assert.sameValue(n,3);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = false := by kernel_rfl
theorem excluded_native_arrow : admitted r#"var n=2
var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n=>;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,dst);assert.sameValue(n,3);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = false := by kernel_rfl
theorem excluded_shadow_global : admitted r#"var Reflect;var o={};Object.defineProperty(o,"a",{set:function(){Reflect=this;}});var c=Object.create(o);var r=Reflect.set(c,"a",0);assert.sameValue(Reflect,c);"# = false := by kernel_rfl
theorem excluded_cross_key : admitted r#"var seen;var o={};Object.defineProperty(o,"__proto__",{set:function(){seen=this;}});var c=Object.create(o);var r=Reflect.set(c,"__proto__",0);assert.sameValue(seen,c);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var q;var rec={};Object.defineProperty(rec,"v",{set:function(){q=arguments;return false;}});var out=Reflect.set(rec,"v",41);assert.sameValue(q[0],41);assert.sameValue(out,true);side();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_postfix_line
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_return_line
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_no_asi
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_native_arrow
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_shadow_global
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_cross_key
#print axioms JsProof.Test262.ReflectSetter.Boundary.excluded_tail
end JsProof.Test262.ReflectSetter.Boundary

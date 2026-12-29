import Test262ReflectSetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectSetter.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := ReflectSetter.lexAll s | none
  let p ← ReflectSetter.parse ts
  return ReflectSetter.check m helper p

theorem wrong_receiver : checked .both false r#"var n=2
var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n++;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,child);assert.sameValue(n,3);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = some false := by kernel_rfl
theorem wrong_return : checked .both false r#"var q;var rec={};Object.defineProperty(rec,"v",{set:function(){q=arguments;return false;}});var out=Reflect.set(rec,"v",41);assert.sameValue(q[0],41);assert.sameValue(out,false);"# = some false := by kernel_rfl
theorem wrong_count : checked .both false r#"var n=2
var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n++;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,dst);assert.sameValue(n,4);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = some false := by kernel_rfl
theorem wrong_args : checked .both false r#"var q;var rec={};Object.defineProperty(rec,"v",{set:function(){q=arguments;return false;}});var out=Reflect.set(rec,"v",41);assert.sameValue(q[0],9);assert.sameValue(out,true);"# = some false := by kernel_rfl
theorem shadow_capture : checked .both false r#"var n=2;var o={};Object.defineProperty(o,"b",{set:function(n){n++;}});var r=Reflect.set(o,"b",0);assert.sameValue(n,3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectSetter.Wrong.wrong_receiver
#print axioms JsProof.Test262.ReflectSetter.Wrong.wrong_return
#print axioms JsProof.Test262.ReflectSetter.Wrong.wrong_count
#print axioms JsProof.Test262.ReflectSetter.Wrong.wrong_args
#print axioms JsProof.Test262.ReflectSetter.Wrong.shadow_capture
end JsProof.Test262.ReflectSetter.Wrong

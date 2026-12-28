import Test262ReflectSetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectSetter.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := ReflectSetter.lexAll s | none
  let p ← ReflectSetter.parse ts
  return ReflectSetter.check m helper p

theorem inherited_explicit : checked .both false r#"var n=2
var acc;var got;var base={};var dst={};Object.defineProperty(base,"q",{set:function(z){acc=arguments;got=this;n++;return false;}});var child=Object.create(base);var ok=Reflect.set(child,"q","a",dst);assert.sameValue(ok,true);assert.sameValue(got,dst);assert.sameValue(n,3);assert.sameValue(acc.length,1);assert.sameValue(acc[0],"a");"# = some true := by kernel_rfl
theorem default_receiver : checked .both false r#"var seen;var o={};Object.defineProperty(o,"a",{set:function(){seen=this;}});var c=Object.create(o);var r=Reflect.set(c,"a",0);assert.sameValue(seen,c);"# = some true := by kernel_rfl
theorem discard_false : checked .both false r#"var q;var rec={};Object.defineProperty(rec,"v",{set:function(){q=arguments;return false;}});var out=Reflect.set(rec,"v",41);assert.sameValue(q[0],41);assert.sameValue(out,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectSetter.Ordinary.inherited_explicit
#print axioms JsProof.Test262.ReflectSetter.Ordinary.default_receiver
#print axioms JsProof.Test262.ReflectSetter.Ordinary.discard_false
end JsProof.Test262.ReflectSetter.Ordinary

import Test262JSONCallback
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONCallback.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONCallback.lexAll s | none
  let c ← JSONCallback.parse ts
  return JSONCallback.check c

theorem shared_wrong : checked r#"var leaf=[];assert.throws(TypeError,function(){JSON.stringify({a:leaf,b:leaf});});"# = some false := by kernel_rfl
theorem getter_wrong : checked r#"assert.throws(TypeError,function(){JSON.stringify({get x(){throw new Test262Error();}});});"# = some false := by kernel_rfl
theorem omit_wrong : checked r#"var r={get a(){delete this.b;return false;},b:4};assert.sameValue(JSON.stringify(r),'{"a":false,"b":4}');"# = some false := by kernel_rfl
theorem late_wrong : checked r#"var record={get key(){delete this.next;return 7;},next:3};var transform=function(a,b){if(a==='next'){return 8;}return b;};assert.sameValue(JSON.stringify(record,transform),'{"key":7}');"# = some false := by kernel_rfl
theorem callback_wrong : checked r#"var r=[[]];assert.throws(Test262Error,function(){JSON.stringify(r,function(k,v){return r;});});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONCallback.Wrong.shared_wrong
#print axioms JsProof.Test262.JSONCallback.Wrong.getter_wrong
#print axioms JsProof.Test262.JSONCallback.Wrong.omit_wrong
#print axioms JsProof.Test262.JSONCallback.Wrong.late_wrong
#print axioms JsProof.Test262.JSONCallback.Wrong.callback_wrong

end JsProof.Test262.JSONCallback.Wrong

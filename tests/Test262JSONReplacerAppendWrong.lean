import Test262JSONReplacerAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerAppend.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerAppend.lexAll s | none
  let c ← JSONReplacerAppend.parse ts
  return JSONReplacerAppend.check c

theorem once : checked r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(n,x){if(x&&x.tag){x.tag+="b";}return x;}),"{\"tag\":\"abb\"}");"# = some false := by kernel_rfl
theorem order : checked r#"assert.sameValue(JSON.stringify({toJSON:function(){return "a";}},function(n,x){return x+"b";}),"\"ba\"");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerAppend.Wrong.once
#print axioms JsProof.Test262.JSONReplacerAppend.Wrong.order

end JsProof.Test262.JSONReplacerAppend.Wrong

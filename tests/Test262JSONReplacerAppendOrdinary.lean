import Test262JSONReplacerAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerAppend.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerAppend.lexAll s | none
  let c ← JSONReplacerAppend.parse ts
  return JSONReplacerAppend.check c

theorem append : checked r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(n,x){if(x&&x.tag){x.tag+="b";}return x;}),"{\"tag\":\"ab\"}");"# = some true := by kernel_rfl
theorem text : checked r#"assert.sameValue(JSON.stringify({toJSON:function(){return "a";}},function(n,x){return x+"b";}),"\"ab\"");"# = some true := by kernel_rfl
theorem skip : checked r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":""};}},function(n,x){if(x&&x.tag){x.tag+="b";}return x;}),"{\"tag\":\"\"}");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerAppend.Ordinary.append
#print axioms JsProof.Test262.JSONReplacerAppend.Ordinary.text
#print axioms JsProof.Test262.JSONReplacerAppend.Ordinary.skip

end JsProof.Test262.JSONReplacerAppend.Ordinary

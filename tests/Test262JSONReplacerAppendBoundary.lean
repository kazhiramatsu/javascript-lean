import Test262JSONReplacerAppend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerAppend.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONReplacerAppend.lexAll s | return false
  return (JSONReplacerAppend.parse ts).isSome

theorem excluded_binding : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(x,x){if(x&&x.tag){x.tag+="b";}return x;}),"{\"tag\":\"ab\"}");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(n,x){if(x&&n.tag){x.tag+="b";}return x;}),"{\"tag\":\"ab\"}");"# = false := by kernel_rfl
theorem excluded_target : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(n,x){if(x&&x.tag){x.tail+="b";}return x;}),"{\"tag\":\"ab\"}");"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return "a";}},function(n,x){return
x+"b";}),"\"ab\"");"# = false := by kernel_rfl
theorem excluded_badName : admitted r#"assert.sameValue(JSON.stringify({toJSON:function(){return {"tag":"a"};}},function(n,x){if(x&&x.<){x.<+="b";}return x;}),"{\"tag\":\"ab\"}");"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerAppend.Boundary.excluded_binding
#print axioms JsProof.Test262.JSONReplacerAppend.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONReplacerAppend.Boundary.excluded_target
#print axioms JsProof.Test262.JSONReplacerAppend.Boundary.excluded_restricted
#print axioms JsProof.Test262.JSONReplacerAppend.Boundary.excluded_badName

end JsProof.Test262.JSONReplacerAppend.Boundary

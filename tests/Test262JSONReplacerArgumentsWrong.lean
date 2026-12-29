import Test262JSONReplacerArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerArguments.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerArguments.lexAll s | none
  let c ← JSONReplacerArguments.parse ts
  return JSONReplacerArguments.check c

theorem wrong_id : checked r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var left={x:0};var right={x:0};var root={value:left};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'value',right]);"# = some false := by kernel_rfl
theorem wrong_key : checked r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var root={'':'miss',visible:4};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'missing',4]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerArguments.Wrong.wrong_id
#print axioms JsProof.Test262.JSONReplacerArguments.Wrong.wrong_key

end JsProof.Test262.JSONReplacerArguments.Wrong

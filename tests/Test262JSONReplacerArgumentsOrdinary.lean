import Test262JSONReplacerArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerArguments.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerArguments.lexAll s | none
  let c ← JSONReplacerArguments.parse ts
  return JSONReplacerArguments.check c

theorem alias_log : checked r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var ref=[true];var root={z:{toJSON:function(){return ref;}}};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'z',ref]);assert.compareArray(logs[1],[ref,'0',true]);"# = some true := by kernel_rfl
theorem omit_empty : checked r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var root={'':'miss',visible:4};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'visible',4]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerArguments.Ordinary.alias_log
#print axioms JsProof.Test262.JSONReplacerArguments.Ordinary.omit_empty

end JsProof.Test262.JSONReplacerArguments.Ordinary

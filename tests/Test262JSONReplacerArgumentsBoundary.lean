import Test262JSONReplacerArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerArguments.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONReplacerArguments.lexAll s | return false
  return (JSONReplacerArguments.parse ts).isSome

theorem excluded_dup : admitted r#"var logs=[];var fn=function(k,k){if(k!==''){logs.push([this,k,v]);}return v;};var root={'':'miss',visible:4};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'visible',4]);"# = false := by kernel_rfl
theorem excluded_bad_this : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([v,k,v]);}return v;};var root={'':'miss',visible:4};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'visible',4]);"# = false := by kernel_rfl
theorem excluded_reversed : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,v,k]);}return v;};var root={'':'miss',visible:4};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'visible',4]);"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var ref=[true];var root={z:{toJSON:function(){return logs;}}};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'z',ref]);assert.compareArray(logs[1],[ref,'0',true]);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var ref=[true];var root={z:{toJSON:function(){return
ref;}}};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'z',ref]);assert.compareArray(logs[1],[ref,'0',true]);"# = false := by kernel_rfl
theorem excluded_not_three : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var ref=[true];var root={z:{toJSON:function(){return ref;}}};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'z']);assert.compareArray(logs[1],[ref,'0',true]);"# = false := by kernel_rfl
theorem excluded_early : admitted r#"var logs=[];var fn=function(k,v){if(k!==''){logs.push([this,k,v]);}return v;};var root={'':'miss',visible:later};assert.sameValue(JSON.stringify(root,fn),JSON.stringify(root));assert.compareArray(logs[0],[root,'visible',4]);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_dup
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_bad_this
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_reversed
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_hidden
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_newline
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_not_three
#print axioms JsProof.Test262.JSONReplacerArguments.Boundary.excluded_early

end JsProof.Test262.JSONReplacerArguments.Boundary

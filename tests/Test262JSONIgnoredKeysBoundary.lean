import Test262JSONIgnoredKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONIgnoredKeys.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONIgnoredKeys.lexAll s | return false
  return (JSONIgnoredKeys.parse ts).isSome

theorem excluded_key : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=['toJSON'];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_num : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[1];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_wrapped : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[new String('x')];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var x=new Proxy({},{get:function(k,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var x=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_loose : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_split : admitted r#"var x=new Proxy({},{get:function(o,k){if(k! =='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return
'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var x=new Proxy({},{get:function(o,k){if(k!=='toJSON'){throw new Test262Error();}},});var mask=[{toString:function(){return 'ignored';}},Symbol(),false,undefined,];assert.sameValue(JSON.stringify(x,mask),'{}');more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_key
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_num
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_wrapped
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_duplicate
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_loose
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_split
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_line
#print axioms JsProof.Test262.JSONIgnoredKeys.Boundary.excluded_tail

end JsProof.Test262.JSONIgnoredKeys.Boundary

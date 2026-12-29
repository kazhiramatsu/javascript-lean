import Test262JSONVisibility
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONVisibility.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONVisibility.lexAll s | none
  let c ← JSONVisibility.parse ts
  return JSONVisibility.check c

theorem proxy_chain : checked r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = some true := by kernel_rfl
theorem shifted_slot : checked r#"var a=new Proxy({length:7,attr:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.attr=7;use=function(k,v){if(k==='attr'){saw=true;}this[2]=a;return v;};saw=false;JSON.parse('[3,null,7]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='attr'){saw=true;}this[2]=b;return v;};saw=false;JSON.parse('[3,null,7]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='attr'){saw=true;}this[2]=c;return v;};saw=false;JSON.parse('[3,null,7]',use);assert.sameValue(saw,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONVisibility.Ordinary.proxy_chain
#print axioms JsProof.Test262.JSONVisibility.Ordinary.shifted_slot

end JsProof.Test262.JSONVisibility.Ordinary

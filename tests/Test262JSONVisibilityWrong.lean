import Test262JSONVisibility
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONVisibility.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONVisibility.lexAll s | none
  let c ← JSONVisibility.parse ts
  return JSONVisibility.check c

theorem array_key : checked r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = some false := by kernel_rfl
theorem nested_key : checked r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);"# = some false := by kernel_rfl
theorem record_key : checked r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONVisibility.Wrong.array_key
#print axioms JsProof.Test262.JSONVisibility.Wrong.nested_key
#print axioms JsProof.Test262.JSONVisibility.Wrong.record_key

end JsProof.Test262.JSONVisibility.Wrong

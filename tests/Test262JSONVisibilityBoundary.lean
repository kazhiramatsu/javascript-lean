import Test262JSONVisibility
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONVisibility.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONVisibility.lexAll s | return false
  return (JSONVisibility.parse ts).isSome

theorem excluded_prototype : admitted r#"var a=new Proxy({length:7,__proto__:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.__proto__=7;use=function(k,v){if(k==='__proto__'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='__proto__'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='__proto__'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(saw,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_line_terminator : admitted r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return
v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_missing_reset : admitted r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_other_target : admitted r#"var a=new Proxy({length:7,extra:false},{});var b=new Proxy([],{});var c=new Proxy(a,{});var saw,use;b.extra=7;use=function(k,v){if(k==='extra'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='extra'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='extra'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl
theorem excluded_operator_slot : admitted r#"var a=new Proxy({length:7,>:false},{});var b=new Proxy([],{});var c=new Proxy(b,{});var saw,use;b.> =7;use=function(k,v){if(k==='>'){saw=true;}this[1]=a;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,true);use=function(k,v){if(k==='>'){saw=true;}this[1]=b;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);use=function(k,v){if(k==='>'){saw=true;}this[1]=c;return v;};saw=false;JSON.parse('[4,8]',use);assert.sameValue(saw,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_prototype
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_line_terminator
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_missing_reset
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_other_target
#print axioms JsProof.Test262.JSONVisibility.Boundary.excluded_operator_slot

end JsProof.Test262.JSONVisibility.Boundary

import Test262JSONForwardReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardReplace.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONForwardReplace.lexAll s | none
  let c ← JSONForwardReplace.parse ts
  return JSONForwardReplace.check c

theorem stale_token : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,'1');}return v;};const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = some false := by kernel_rfl
theorem lost_token : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;};const result=JSON.parse('{"a":0,"b":8.00}',fn);assert.sameValue(result.b,8);}"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[{item:"abc"}];for(const x of choices){let done=false;let ids=['a','b',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('{"a":7,"b":8}',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='a'){if(!done){this.b=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);inspect(out,['a','b'],`shape ${x}`);assert.sameValue(out.b,8);}"# = some false := by kernel_rfl
theorem extra_label : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,1);assert.compareArray(out,[7,x],`picked ${x}`);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardReplace.Wrong.stale_token
#print axioms JsProof.Test262.JSONForwardReplace.Wrong.lost_token
#print axioms JsProof.Test262.JSONForwardReplace.Wrong.wrong_identity
#print axioms JsProof.Test262.JSONForwardReplace.Wrong.extra_label

end JsProof.Test262.JSONForwardReplace.Wrong

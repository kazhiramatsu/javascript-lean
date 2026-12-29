import Test262JSONForwardReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardReplace.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONForwardReplace.lexAll s | none
  let c ← JSONForwardReplace.parse ts
  return JSONForwardReplace.check c

theorem item_array : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}"# = some true := by kernel_rfl
theorem item_record : checked r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[{item:"abc"}];for(const x of choices){let done=false;let ids=['a','b',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('{"a":7,"b":8}',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='a'){if(!done){this.b=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);inspect(out,['a','b'],`shape ${x}`);assert.sameValue(out.b,x);}"# = some true := by kernel_rfl
theorem overwritten : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;};const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = some true := by kernel_rfl
theorem same_number : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,'8.00');}return v;};const result=JSON.parse('{"a":0,"b":8.00}',fn);assert.sameValue(result.b,8);}"# = some true := by kernel_rfl
theorem new_zero : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=0;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,0);assert.sameValue(source,undefined);}return v;};const result=JSON.parse('{"a":0,"b":-0}',fn);assert.sameValue(result.b,0);}"# = some true := by kernel_rfl
theorem asi_declaration : checked r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;}/*
*/const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = some true := by kernel_rfl
theorem asi_assertion : checked r#"{let n=0;const names=['0','1',''];const change=function(key,val,{source}){assert.sameValue(key,names[n++]);if(key==='0'){this[1]=9;}else if(key==='1'){assert.sameValue(source,undefined);}return val;}
assert.compareArray(JSON.parse('[1, {"x":2}]',change),[1,9],'nested');}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.item_array
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.item_record
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.overwritten
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.same_number
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.new_zero
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.asi_declaration
#print axioms JsProof.Test262.JSONForwardReplace.Ordinary.asi_assertion

end JsProof.Test262.JSONForwardReplace.Ordinary

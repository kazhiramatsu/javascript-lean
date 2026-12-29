import Test262JSONForwardReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONForwardReplace.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONForwardReplace.lexAll s | return false
  return (JSONForwardReplace.parse ts).isSome

theorem excluded_dynamic : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[[...other]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[j]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(JSON,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(v,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;};const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = false := by kernel_rfl
theorem excluded_wrong_guard : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}"# = false := by kernel_rfl
theorem excluded_counter : admitted r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[++cursor]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;};const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = false := by kernel_rfl
theorem excluded_coercion : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[{toString:"abc"}];for(const x of choices){let done=false;let ids=['a','b',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('{"a":7,"b":8}',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='a'){if(!done){this.b=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);inspect(out,['a','b'],`shape ${x}`);assert.sameValue(out.b,x);}"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x}`);}var choices;"# = false := by kernel_rfl
theorem excluded_observer : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[["w"]];for(const x of choices){let done=false;let ids=['0','1',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('[7,8]',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='0'){if(!done){this[1]=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);assert.compareArray(out,[7,x],`picked ${x.toString()}`);}"# = false := by kernel_rfl
theorem excluded_no_asi : admitted r#"{let cursor=0;const labels=['a','b',''];const fn=function(k,v,{source}){assert.sameValue(k,labels[cursor++]);if(k==='a'){this.b=8;assert.sameValue(source,'0');}else if(k==='b'){assert.sameValue(v,8);assert.sameValue(source,undefined);}return v;} const result=JSON.parse('{"a":0,"b":1}',fn);assert.sameValue(result.b,8);}"# = false := by kernel_rfl
theorem excluded_broken_return : admitted r#"{let n=0;const names=['0','1',''];const change=function(key,val,{source}){assert.sameValue(key,names[n++]);if(key==='0'){this[1]=9;}else if(key==='1'){assert.sameValue(source,undefined);}return
val;}
assert.compareArray(JSON.parse('[1, {"x":2}]',change),[1,9],'nested');}"# = false := by kernel_rfl
theorem excluded_broken_increment : admitted r#"{let n=0;const names=['0','1',''];const change=function(key,val,{source}){assert.sameValue(key,names[n
++]);if(key==='0'){this[1]=9;}else if(key==='1'){assert.sameValue(source,undefined);}return val;}
assert.compareArray(JSON.parse('[1, {"x":2}]',change),[1,9],'nested');}"# = false := by kernel_rfl
theorem excluded_operator_seed : admitted r#"function inspect(it,names,hint){assert.compareArray(Object.getOwnPropertyNames(it),names,`${hint}: keys`);assert.compareArray(Object.getOwnPropertySymbols(it),[],`${hint}: symbols`);}const choices=[{<:"v"}];for(const x of choices){let done=false;let ids=['a','b',''];if(typeof x==='object'){ids.splice(1,0,...Object.keys(x));}const out=JSON.parse('{"a":7,"b":8}',function(j,y,{source}){assert.sameValue(j,ids.shift());if(j==='a'){if(!done){this.b=x;done=true;}}else if(j!==''){assert.sameValue(source,undefined);}return this[j];});assert.sameValue(ids.length,0);inspect(out,['a','b'],`shape ${x}`);assert.sameValue(out.b,x);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_dynamic
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_computed
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_wrong_guard
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_counter
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_coercion
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_repeated
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_observer
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_no_asi
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_broken_return
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_broken_increment
#print axioms JsProof.Test262.JSONForwardReplace.Boundary.excluded_operator_seed

end JsProof.Test262.JSONForwardReplace.Boundary

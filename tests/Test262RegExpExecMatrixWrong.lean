import Test262RegExpExecMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecMatrix.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecMatrix.lexAll s | none
  let c ← RegExpExecMatrix.parse ts
  return RegExpExecMatrix.check c

theorem changed_sign : checked r#"const grid=[
{regExp:/M/,lastIndex:-0,input:"M",result:0},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = some false := by kernel_rfl
theorem partial_commit : checked r#"const grid=[
{regExp:/K/g,lastIndex:1,input:"Kk",result:0},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,0);
assert.sameValue(seen,true);}"# = some false := by kernel_rfl
theorem skip_callback : checked r#"const grid=[
{regExp:/H/,lastIndex:5,input:"",result:5},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,false);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecMatrix.Wrong.changed_sign
#print axioms JsProof.Test262.RegExpExecMatrix.Wrong.partial_commit
#print axioms JsProof.Test262.RegExpExecMatrix.Wrong.skip_callback

end JsProof.Test262.RegExpExecMatrix.Wrong

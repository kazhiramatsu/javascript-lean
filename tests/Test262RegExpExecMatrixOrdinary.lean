import Test262RegExpExecMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecMatrix.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecMatrix.lexAll s | none
  let c ← RegExpExecMatrix.parse ts
  return RegExpExecMatrix.check c

theorem minus_and_sticky : checked r#"const grid=[
{regExp:/X/,lastIndex:-0,input:"Y",result:-0},
{regExp:/q/y,lastIndex:1,input:"uq",result:2},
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
assert.sameValue(seen,true);}"# = some true := by kernel_rfl
theorem beyond : checked r#"const grid=[
{regExp:/w/g,lastIndex:13,input:"wt",result:0},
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
Object.defineProperty(x,"lastIndex",{value:-5,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,-5);
assert.sameValue(seen,true);}"# = some true := by kernel_rfl
theorem negative_to_length : checked r#"const grid=[
{regExp:/z/gy,lastIndex:-8,input:"za",result:1},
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
Object.defineProperty(x,"lastIndex",{value:-0,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,-0);
assert.sameValue(seen,true);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecMatrix.Ordinary.minus_and_sticky
#print axioms JsProof.Test262.RegExpExecMatrix.Ordinary.beyond
#print axioms JsProof.Test262.RegExpExecMatrix.Ordinary.negative_to_length

end JsProof.Test262.RegExpExecMatrix.Ordinary

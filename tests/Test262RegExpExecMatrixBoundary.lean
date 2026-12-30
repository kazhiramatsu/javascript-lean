import Test262RegExpExecMatrix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecMatrix.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpExecMatrix.lexAll s | return false
  return (RegExpExecMatrix.parse ts).isSome

theorem excluded_shadow : admitted r#"const grid=[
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
let x=new RegExp(regExp);let Object=false;
x.lastIndex={valueOf(){assert.sameValue(Object,false);Object=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(Object,true);}"# = false := by kernel_rfl
theorem excluded_lost_write : admitted r#"const grid=[
{regExp:/X/,lastIndex:-0,input:"Y",result:-0},
{regExp:/q/y,lastIndex:1,input:"uq",result:2},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:true});
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = false := by kernel_rfl
theorem excluded_wrong_branch : admitted r#"const grid=[
{regExp:/X/,lastIndex:-0,input:"Y",result:-0},
{regExp:/q/y,lastIndex:1,input:"uq",result:2},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global&&x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = false := by kernel_rfl
theorem excluded_other_target : admitted r#"const grid=[
{regExp:/X/,lastIndex:-0,input:"Y",result:-0},
{regExp:/q/y,lastIndex:1,input:"uq",result:2},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global||y.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = false := by kernel_rfl
theorem excluded_split_arrow : admitted r#"const grid=[
{regExp:/X/,lastIndex:-0,input:"Y",result:-0},
{regExp:/q/y,lastIndex:1,input:"uq",result:2},
];
for(let {regExp,lastIndex,input,result} of grid){
let m=new RegExp(regExp);m.lastIndex=lastIndex;m.exec(input);
assert.sameValue(m.lastIndex,result);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);
Object.defineProperty(x,"lastIndex",{value:lastIndex,writable:false});
if(x.global||x.sticky){assert.throws(TypeError,()
=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,lastIndex);}
for(let {regExp,lastIndex,input} of grid){
let x=new RegExp(regExp);let seen=false;
x.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;
Object.defineProperty(x,"lastIndex",{value:17,writable:false});
return lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = false := by kernel_rfl
theorem excluded_early_return : admitted r#"const grid=[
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
return
 lastIndex;}};
if(x.global||x.sticky){assert.throws(TypeError,()=>x.exec(input));}else{x.exec(input);}
assert.sameValue(x.lastIndex,17);
assert.sameValue(seen,true);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_lost_write
#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_wrong_branch
#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_other_target
#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_split_arrow
#print axioms JsProof.Test262.RegExpExecMatrix.Boundary.excluded_early_return

end JsProof.Test262.RegExpExecMatrix.Boundary

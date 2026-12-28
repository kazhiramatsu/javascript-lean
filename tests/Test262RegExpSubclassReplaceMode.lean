import Test262RegExpSubclassReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSubclassReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem mode_case : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const samples=[[["b","yig"],"Bxb","z","zxb"]];
let count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;
assert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}"# = some true := by kernel_rfl

theorem mode_range : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const samples=[[["[C-Q]","yg"],"FCbD","!","!!bD"]];
let count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;
assert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}"# = some true := by kernel_rfl

theorem mode_empty : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const samples=[[["","g"],"x","!","!x!"]];
let count=0; for(const [[reStr,flags],thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,flags); called=0; const actual=thisValue.replaceAll(searchValue,replaceValue);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/${flags}, '${replaceValue}')`;
assert.sameValue(called,1,message); assert.sameValue(actual,expected,message); count+=1;}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSubclassReplace.Controls

#print axioms JsProof.Test262.RegExpSubclassReplace.Controls.mode_case
#print axioms JsProof.Test262.RegExpSubclassReplace.Controls.mode_range
#print axioms JsProof.Test262.RegExpSubclassReplace.Controls.mode_empty

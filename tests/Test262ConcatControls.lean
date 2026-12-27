import Test262Concat
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ConcatScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem order : checked r#"var x=[1];var arr=x.concat([2,,4],5);assert.sameValue(arr[3],4);"# = some true := by kernel_rfl

theorem orderWrong : checked r#"var x=[1];var arr=x.concat([2,,4],5);assert.sameValue(arr[3],5);"# = some false := by kernel_rfl

theorem sparse : checked r#"var x=[1];var arr=x.concat([2,,4],5);assert.sameValue(arr.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem sparseWrong : checked r#"var x=[1];var arr=x.concat([2,,4],5);assert.sameValue(arr.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem tailHole : checked r#"var x=[0];var arr=x.concat([,,]);assert.sameValue(arr.length,3);"# = some true := by kernel_rfl

theorem tailHoleWrong : checked r#"var x=[0];var arr=x.concat([,,]);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem noArgumentAlias : checked r#"var x=[1,2];var arr=x.concat();arr[0]=7;assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem noArgumentAliasWrong : checked r#"var x=[1,2];var arr=x.concat();arr[0]=7;assert.sameValue(x[0],7);"# = some false := by kernel_rfl

theorem objectIdentity : checked r#"var x={};var arr=[].concat(x);assert.sameValue(arr[0],x);"# = some true := by kernel_rfl

theorem objectIdentityWrong : checked r#"var x={};var arr=[].concat(x);assert.sameValue(arr[0],arr);"# = some false := by kernel_rfl

theorem objectBranded : checked r#"var obj={length:3,0:5};var arr=[].concat(obj);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem objectBrandedWrong : checked r#"var obj={length:3,0:5};var arr=[].concat(obj);assert.sameValue(arr.length,3);"# = some false := by kernel_rfl

theorem objectForced : checked r#"var obj={length:3,0:5};obj[Symbol.isConcatSpreadable]=true;var arr=[].concat(obj);assert.sameValue(arr.length,3);"# = some true := by kernel_rfl

theorem objectForcedWrong : checked r#"var obj={length:3,0:5};obj[Symbol.isConcatSpreadable]=true;var arr=[].concat(obj);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem objectHole : checked r#"var obj={length:3,0:5};obj[Symbol.isConcatSpreadable]=1;var arr=[].concat(obj);assert.sameValue(arr.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem objectHoleWrong : checked r#"var obj={length:3,0:5};obj[Symbol.isConcatSpreadable]=1;var arr=[].concat(obj);assert.sameValue(arr.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem presentUndefined : checked r#"var obj={length:3,0:undefined};obj[Symbol.isConcatSpreadable]=true;var arr=[].concat(obj);assert.sameValue(arr.hasOwnProperty(0),true);"# = some true := by kernel_rfl

theorem presentUndefinedWrong : checked r#"var obj={length:3,0:undefined};obj[Symbol.isConcatSpreadable]=true;var arr=[].concat(obj);assert.sameValue(arr.hasOwnProperty(0),false);"# = some false := by kernel_rfl

theorem preventArray : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=false;var arr=x.concat(0);assert.sameValue(arr[0],x);"# = some true := by kernel_rfl

theorem preventArrayWrong : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=false;var arr=x.concat(0);assert.sameValue(arr[0],1);"# = some false := by kernel_rfl

theorem nullFlag : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=null;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem nullFlagWrong : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=null;var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some false := by kernel_rfl

theorem undefinedFlag : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=undefined;var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem undefinedFlagWrong : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=undefined;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem zeroFlag : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=-0;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem zeroFlagWrong : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=-0;var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some false := by kernel_rfl

theorem nanFlag : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=NaN;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem nanFlagWrong : checked r#"var x=[1,2];x[Symbol.isConcatSpreadable]=NaN;var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some false := by kernel_rfl

theorem truthyObjectFlag : checked r#"var x={length:2};x[Symbol.isConcatSpreadable]={};var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem truthyObjectFlagWrong : checked r#"var x={length:2};x[Symbol.isConcatSpreadable]={};var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem truthySymbolFlag : checked r#"var x={length:2};x[Symbol.isConcatSpreadable]=Symbol();var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem truthySymbolFlagWrong : checked r#"var x={length:2};x[Symbol.isConcatSpreadable]=Symbol();var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem inheritedFlag : checked r#"var x={length:2};Object.prototype[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem inheritedFlagWrong : checked r#"var x={length:2};Object.prototype[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem inheritedRead : checked r#"var x=[0,,2];Array.prototype[1]=7;var arr=x.concat();assert.sameValue(arr.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem inheritedReadWrong : checked r#"var x=[0,,2];Array.prototype[1]=7;var arr=x.concat();assert.sameValue(arr.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem createIgnoresSetter : checked r#"var x=[0];Object.defineProperty(Array.prototype,'0',{get(){return 5;}});var arr=x.concat();assert.sameValue(arr[0],0);"# = some true := by kernel_rfl

theorem createIgnoresSetterWrong : checked r#"var x=[0];Object.defineProperty(Array.prototype,'0',{get(){return 5;}});var arr=x.concat();assert.sameValue(arr[0],5);"# = some false := by kernel_rfl

theorem genericLength : checked r#"var x={length:'3.9',2:7};x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr[2],7);"# = some true := by kernel_rfl

theorem genericLengthWrong : checked r#"var x={length:'3.9',2:7};x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr[2],undefined);"# = some false := by kernel_rfl

theorem negativeLength : checked r#"var x={length:-4};x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr.length,0);"# = some true := by kernel_rfl

theorem negativeLengthWrong : checked r#"var x={length:-4};x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem lengthAfterFlag : checked r#"var x={length:2,0:1,1:2};Object.defineProperty(x,Symbol.isConcatSpreadable,{get(){x.length=1;return true;}});var arr=[].concat(x);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem lengthAfterFlagWrong : checked r#"var x={length:2,0:1,1:2};Object.defineProperty(x,Symbol.isConcatSpreadable,{get(){x.length=1;return true;}});var arr=[].concat(x);assert.sameValue(arr.length,2);"# = some false := by kernel_rfl

theorem ignoreLength : checked r#"var x={};Object.defineProperty(x,'length',{get(){throw new Test262Error();}});var arr=[].concat(x);assert.sameValue(arr[0],x);"# = some true := by kernel_rfl

theorem ignoreLengthWrong : checked r#"var x={};Object.defineProperty(x,'length',{get(){throw new Test262Error();}});var arr=[].concat(x);assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem lengthOnce : checked r#"var x={length:2,1:7};x[Symbol.isConcatSpreadable]=true;Object.defineProperty(x,'0',{get(){x.length=1;return 5;}});var arr=[].concat(x);assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem lengthOnceWrong : checked r#"var x={length:2,1:7};x[Symbol.isConcatSpreadable]=true;Object.defineProperty(x,'0',{get(){x.length=1;return 5;}});var arr=[].concat(x);assert.sameValue(arr[1],undefined);"# = some false := by kernel_rfl

theorem priorGetter : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=6;return 3;}});var arr=[].concat(x,y);assert.sameValue(arr[1],6);"# = some true := by kernel_rfl

theorem priorGetterWrong : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=6;return 3;}});var arr=[].concat(x,y);assert.sameValue(arr[1],1);"# = some false := by kernel_rfl

end JsProof.Test262.ConcatScripts.Controls

#print axioms JsProof.Test262.ConcatScripts.Controls.order
#print axioms JsProof.Test262.ConcatScripts.Controls.orderWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.sparse
#print axioms JsProof.Test262.ConcatScripts.Controls.sparseWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.tailHole
#print axioms JsProof.Test262.ConcatScripts.Controls.tailHoleWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.noArgumentAlias
#print axioms JsProof.Test262.ConcatScripts.Controls.noArgumentAliasWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.objectIdentity
#print axioms JsProof.Test262.ConcatScripts.Controls.objectIdentityWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.objectBranded
#print axioms JsProof.Test262.ConcatScripts.Controls.objectBrandedWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.objectForced
#print axioms JsProof.Test262.ConcatScripts.Controls.objectForcedWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.objectHole
#print axioms JsProof.Test262.ConcatScripts.Controls.objectHoleWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.presentUndefined
#print axioms JsProof.Test262.ConcatScripts.Controls.presentUndefinedWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.preventArray
#print axioms JsProof.Test262.ConcatScripts.Controls.preventArrayWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.nullFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.nullFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.undefinedFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.undefinedFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.zeroFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.zeroFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.nanFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.nanFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.truthyObjectFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.truthyObjectFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.truthySymbolFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.truthySymbolFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.inheritedFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.inheritedFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.inheritedRead
#print axioms JsProof.Test262.ConcatScripts.Controls.inheritedReadWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.createIgnoresSetter
#print axioms JsProof.Test262.ConcatScripts.Controls.createIgnoresSetterWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.genericLength
#print axioms JsProof.Test262.ConcatScripts.Controls.genericLengthWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.negativeLength
#print axioms JsProof.Test262.ConcatScripts.Controls.negativeLengthWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.lengthAfterFlag
#print axioms JsProof.Test262.ConcatScripts.Controls.lengthAfterFlagWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.ignoreLength
#print axioms JsProof.Test262.ConcatScripts.Controls.ignoreLengthWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.lengthOnce
#print axioms JsProof.Test262.ConcatScripts.Controls.lengthOnceWrong
#print axioms JsProof.Test262.ConcatScripts.Controls.priorGetter
#print axioms JsProof.Test262.ConcatScripts.Controls.priorGetterWrong

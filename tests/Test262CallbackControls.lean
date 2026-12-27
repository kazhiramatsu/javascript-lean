import Test262Callback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem findHole : checked r#"function callbackfn(val,idx,obj){return val===undefined;}assert.sameValue([,1].findIndex(callbackfn),0);"# = some true := by kernel_rfl

theorem findHoleWrong : checked r#"function callbackfn(val,idx,obj){return val===undefined;}assert.sameValue([,1].findIndex(callbackfn),-1);"# = some false := by kernel_rfl

theorem someHoles : checked r#"function callbackfn(val,idx,obj){return val===undefined;}assert.sameValue([,1].some(callbackfn),false);"# = some true := by kernel_rfl

theorem someHolesWrong : checked r#"function callbackfn(val,idx,obj){return val===undefined;}assert.sameValue([,1].some(callbackfn),true);"# = some false := by kernel_rfl

theorem findLastHole : checked r#"function callbackfn(val){return true;}assert.sameValue([1,,].findLastIndex(callbackfn),1);"# = some true := by kernel_rfl

theorem findLastHoleWrong : checked r#"function callbackfn(val){return true;}assert.sameValue([1,,].findLastIndex(callbackfn),0);"# = some false := by kernel_rfl

theorem findFirst : checked r#"function callbackfn(val){return val>2;}assert.sameValue([1,3,4].find(callbackfn),3);"# = some true := by kernel_rfl

theorem findFirstWrong : checked r#"function callbackfn(val){return val>2;}assert.sameValue([1,3,4].find(callbackfn),4);"# = some false := by kernel_rfl

theorem findFinal : checked r#"function callbackfn(val){return val>2;}assert.sameValue([1,3,4].findLast(callbackfn),4);"# = some true := by kernel_rfl

theorem findFinalWrong : checked r#"function callbackfn(val){return val>2;}assert.sameValue([1,3,4].findLast(callbackfn),3);"# = some false := by kernel_rfl

theorem stopEarly : checked r#"var called=0;function callbackfn(val,idx,obj){called++;return true;}var result=[1,2].some(callbackfn);assert.sameValue(result,true);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem stopEarlyWrong : checked r#"var called=0;function callbackfn(val,idx,obj){called++;return true;}var result=[1,2].some(callbackfn);assert.sameValue(result,true);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem emptyEvery : checked r#"function callbackfn(){throw new Error();}assert.sameValue([,,].every(callbackfn),true);"# = some true := by kernel_rfl

theorem emptyEveryWrong : checked r#"function callbackfn(){throw new Error();}assert.sameValue([,,].every(callbackfn),false);"# = some false := by kernel_rfl

theorem receiver : checked r#"var thisArg={};function callbackfn(val,idx,obj){return this===thisArg;}assert.sameValue([1].every(callbackfn,thisArg),true);"# = some true := by kernel_rfl

theorem receiverWrong : checked r#"var thisArg={};function callbackfn(val,idx,obj){return this===thisArg;}assert.sameValue([1].every(callbackfn,thisArg),false);"# = some false := by kernel_rfl

theorem original : checked r#"var arr=[0];function callbackfn(val,idx,obj){return obj===arr && idx===0;}assert.sameValue(arr.some(callbackfn),true);"# = some true := by kernel_rfl

theorem originalWrong : checked r#"var arr=[0];function callbackfn(val,idx,obj){return obj===arr && idx===0;}assert.sameValue(arr.some(callbackfn),false);"# = some false := by kernel_rfl

theorem ordinaryArity : checked r#"function callbackfn(){return arguments.length===3;}assert.sameValue([1].every(callbackfn),true);"# = some true := by kernel_rfl

theorem ordinaryArityWrong : checked r#"function callbackfn(){return arguments.length===3;}assert.sameValue([1].every(callbackfn),false);"# = some false := by kernel_rfl

theorem mapHoles : checked r#"function callbackfn(val){return val+1;}var newArr=[,7].map(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[1],8);assert.sameValue(newArr.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem mapHolesWrong : checked r#"function callbackfn(val){return val+1;}var newArr=[,7].map(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[1],8);assert.sameValue(newArr.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem mapInherited : checked r#"Array.prototype[0]=7;function callbackfn(val){return val+1;}var newArr=[,].map(callbackfn);assert.sameValue(newArr.hasOwnProperty(0),true);assert.sameValue(newArr[0],8);"# = some true := by kernel_rfl

theorem mapInheritedWrong : checked r#"Array.prototype[0]=7;function callbackfn(val){return val+1;}var newArr=[,].map(callbackfn);assert.sameValue(newArr.hasOwnProperty(0),true);assert.sameValue(newArr[0],7);"# = some false := by kernel_rfl

theorem filterOriginal : checked r#"var arr=[7];function callbackfn(val,idx,obj){obj[0]=8;return true;}var newArr=arr.filter(callbackfn);assert.sameValue(arr[0],8);assert.sameValue(newArr[0],7);"# = some true := by kernel_rfl

theorem filterOriginalWrong : checked r#"var arr=[7];function callbackfn(val,idx,obj){obj[0]=8;return true;}var newArr=arr.filter(callbackfn);assert.sameValue(arr[0],8);assert.sameValue(newArr[0],8);"# = some false := by kernel_rfl

theorem filterDense : checked r#"function callbackfn(val){return val>1;}var newArr=[,,1,,2,3].filter(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[0],2);"# = some true := by kernel_rfl

theorem filterDenseWrong : checked r#"function callbackfn(val){return val>1;}var newArr=[,,1,,2,3].filter(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[0],1);"# = some false := by kernel_rfl

theorem foldSeed : checked r#"var called=0;function callbackfn(prevVal,curVal,idx,obj){called++;return prevVal+curVal;}assert.sameValue([,1,,2].reduce(callbackfn),3);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem foldSeedWrong : checked r#"var called=0;function callbackfn(prevVal,curVal,idx,obj){called++;return prevVal+curVal;}assert.sameValue([,1,,2].reduce(callbackfn),3);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem explicitUndefined : checked r#"var called=0;function callbackfn(prevVal,curVal,idx,obj){called++;return prevVal===undefined;}assert.sameValue([7].reduce(callbackfn,undefined),true);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem explicitUndefinedWrong : checked r#"var called=0;function callbackfn(prevVal,curVal,idx,obj){called++;return prevVal===undefined;}assert.sameValue([7].reduce(callbackfn,undefined),true);assert.sameValue(called,0);"# = some false := by kernel_rfl

theorem foldArity : checked r#"function callbackfn(){return arguments.length;}assert.sameValue([1].reduce(callbackfn,0),4);"# = some true := by kernel_rfl

theorem foldArityWrong : checked r#"function callbackfn(){return arguments.length;}assert.sameValue([1].reduce(callbackfn,0),3);"# = some false := by kernel_rfl

theorem descending : checked r#"function callbackfn(acc,current){return acc+current;}assert.sameValue([1,2,3].reduceRight(callbackfn,""),"321");"# = some true := by kernel_rfl

theorem descendingWrong : checked r#"function callbackfn(acc,current){return acc+current;}assert.sameValue([1,2,3].reduceRight(callbackfn,""),"123");"# = some false := by kernel_rfl

theorem initial : checked r#"function callbackfn(){throw new Error();}assert.sameValue([,,].reduceRight(callbackfn,8),8);"# = some true := by kernel_rfl

theorem initialWrong : checked r#"function callbackfn(){throw new Error();}assert.sameValue([,,].reduceRight(callbackfn,8),0);"# = some false := by kernel_rfl

theorem shadow : checked r#"var x=2;function callbackfn(x){return x===1;}assert.sameValue([1].every(callbackfn),true);assert.sameValue(x,2);"# = some true := by kernel_rfl

theorem shadowWrong : checked r#"var x=2;function callbackfn(x){return x===1;}assert.sameValue([1].every(callbackfn),true);assert.sameValue(x,1);"# = some false := by kernel_rfl

theorem negativeZero : checked r#"function callbackfn(x){return x+x;}var newArr=[-0].map(callbackfn);assert.sameValue(newArr[0],-0);"# = some true := by kernel_rfl

theorem negativeZeroWrong : checked r#"function callbackfn(x){return x+x;}var newArr=[-0].map(callbackfn);assert.sameValue(newArr[0],0);"# = some false := by kernel_rfl

theorem callbackEffects : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;obj[1]=7;throw new RangeError();}assert.throws(RangeError,function(){arr.forEach(callbackfn);});assert.sameValue(called,1);assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem callbackEffectsWrong : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;obj[1]=7;throw new RangeError();}assert.throws(RangeError,function(){arr.forEach(callbackfn);});assert.sameValue(called,1);assert.sameValue(arr[1],2);"# = some false := by kernel_rfl

theorem readBeforeBody : checked r#"var arr=[1,2];var called=0;function callbackfn(){called++;}Object.defineProperty(arr,"0",{get:function(){throw new TypeError();}});assert.throws(TypeError,function(){arr.forEach(callbackfn);});assert.sameValue(called,0);"# = some true := by kernel_rfl

theorem readBeforeBodyWrong : checked r#"var arr=[1,2];var called=0;function callbackfn(){called++;}Object.defineProperty(arr,"0",{get:function(){throw new TypeError();}});assert.throws(TypeError,function(){arr.forEach(callbackfn);});assert.sameValue(called,1);"# = some false := by kernel_rfl

theorem snapshot : checked r#"var arr=[1];var called=0;function callbackfn(val,idx,obj){called++;obj[1]=2;}assert.sameValue(arr.forEach(callbackfn),undefined);assert.sameValue(arr.length,2);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem snapshotWrong : checked r#"var arr=[1];var called=0;function callbackfn(val,idx,obj){called++;obj[1]=2;}assert.sameValue(arr.forEach(callbackfn),undefined);assert.sameValue(arr.length,2);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem deleteFuture : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;delete obj[1];}arr.forEach(callbackfn);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem deleteFutureWrong : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;delete obj[1];}arr.forEach(callbackfn);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem getterBeforeCallable : checked r#"var obj={};var calls=0;Object.defineProperty(obj,"length",{get:function(){calls++;throw new RangeError();}});assert.throws(RangeError,function(){[].map.call(obj,0);});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem getterBeforeCallableWrong : checked r#"var obj={};var calls=0;Object.defineProperty(obj,"length",{get:function(){calls++;throw new RangeError();}});assert.throws(RangeError,function(){[].map.call(obj,0);});assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem shortCircuit : checked r#"var arr=[0];var calls=0;Object.defineProperty(arr,"1",{get:function(){calls++;return 1;}});function callbackfn(val,idx,obj){return val===0 || obj[1];}assert.sameValue(arr.some(callbackfn),true);assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem shortCircuitWrong : checked r#"var arr=[0];var calls=0;Object.defineProperty(arr,"1",{get:function(){calls++;return 1;}});function callbackfn(val,idx,obj){return val===0 || obj[1];}assert.sameValue(arr.some(callbackfn),true);assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem foldBigInt : checked r#"function callbackfn(acc,current){return acc+current;}assert.sameValue([1n,2n].reduce(callbackfn,0n),3n);"# = some true := by kernel_rfl

theorem foldBigIntWrong : checked r#"function callbackfn(acc,current){return acc+current;}assert.sameValue([1n,2n].reduce(callbackfn,0n),3);"# = some false := by kernel_rfl

theorem invalidNumericLength : checked r#"var obj={0:1,length:"1_0"};var called=0;function callbackfn(){called++;}[].forEach.call(obj,callbackfn);assert.sameValue(called,0);"# = some true := by kernel_rfl

theorem invalidNumericLengthWrong : checked r#"var obj={0:1,length:"1_0"};var called=0;function callbackfn(){called++;}[].forEach.call(obj,callbackfn);assert.sameValue(called,1);"# = some false := by kernel_rfl

theorem missingSeed : checked r#"function callbackfn(){}assert.throws(TypeError,function(){[,].reduce(callbackfn);});"# = some true := by kernel_rfl

theorem missingSeedWrong : checked r#"function callbackfn(){}assert.throws(RangeError,function(){[,].reduce(callbackfn);});"# = some false := by kernel_rfl

theorem emptyInvalidCall : checked r#"assert.throws(TypeError,function(){[].map(null);});"# = some true := by kernel_rfl

theorem emptyInvalidCallWrong : checked r#"assert.throws(RangeError,function(){[].map(null);});"# = some false := by kernel_rfl

theorem convertFailure : checked r#"var obj={length:{valueOf:function(){throw new RangeError();}}};assert.throws(RangeError,function(){[].every.call(obj,undefined);});"# = some true := by kernel_rfl

theorem convertFailureWrong : checked r#"var obj={length:{valueOf:function(){throw new RangeError();}}};assert.throws(TypeError,function(){[].every.call(obj,undefined);});"# = some false := by kernel_rfl

theorem oversizedResult : checked r#"function callbackfn(){}assert.throws(RangeError,function(){[].map.call({length:4294967296},callbackfn);});"# = some true := by kernel_rfl

theorem oversizedResultWrong : checked r#"function callbackfn(){}assert.throws(TypeError,function(){[].map.call({length:4294967296},callbackfn);});"# = some false := by kernel_rfl

end JsProof.Test262.CallbackScripts.Controls

#print axioms JsProof.Test262.CallbackScripts.Controls.findHole
#print axioms JsProof.Test262.CallbackScripts.Controls.findHoleWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.someHoles
#print axioms JsProof.Test262.CallbackScripts.Controls.someHolesWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.findLastHole
#print axioms JsProof.Test262.CallbackScripts.Controls.findLastHoleWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.findFirst
#print axioms JsProof.Test262.CallbackScripts.Controls.findFirstWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.findFinal
#print axioms JsProof.Test262.CallbackScripts.Controls.findFinalWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.stopEarly
#print axioms JsProof.Test262.CallbackScripts.Controls.stopEarlyWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.emptyEvery
#print axioms JsProof.Test262.CallbackScripts.Controls.emptyEveryWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.receiver
#print axioms JsProof.Test262.CallbackScripts.Controls.receiverWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.original
#print axioms JsProof.Test262.CallbackScripts.Controls.originalWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.ordinaryArity
#print axioms JsProof.Test262.CallbackScripts.Controls.ordinaryArityWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.mapHoles
#print axioms JsProof.Test262.CallbackScripts.Controls.mapHolesWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.mapInherited
#print axioms JsProof.Test262.CallbackScripts.Controls.mapInheritedWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.filterOriginal
#print axioms JsProof.Test262.CallbackScripts.Controls.filterOriginalWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.filterDense
#print axioms JsProof.Test262.CallbackScripts.Controls.filterDenseWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.foldSeed
#print axioms JsProof.Test262.CallbackScripts.Controls.foldSeedWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.explicitUndefined
#print axioms JsProof.Test262.CallbackScripts.Controls.explicitUndefinedWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.foldArity
#print axioms JsProof.Test262.CallbackScripts.Controls.foldArityWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.descending
#print axioms JsProof.Test262.CallbackScripts.Controls.descendingWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.initial
#print axioms JsProof.Test262.CallbackScripts.Controls.initialWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.shadow
#print axioms JsProof.Test262.CallbackScripts.Controls.shadowWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.negativeZero
#print axioms JsProof.Test262.CallbackScripts.Controls.negativeZeroWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.callbackEffects
#print axioms JsProof.Test262.CallbackScripts.Controls.callbackEffectsWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.readBeforeBody
#print axioms JsProof.Test262.CallbackScripts.Controls.readBeforeBodyWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.snapshot
#print axioms JsProof.Test262.CallbackScripts.Controls.snapshotWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.deleteFuture
#print axioms JsProof.Test262.CallbackScripts.Controls.deleteFutureWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.getterBeforeCallable
#print axioms JsProof.Test262.CallbackScripts.Controls.getterBeforeCallableWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.shortCircuit
#print axioms JsProof.Test262.CallbackScripts.Controls.shortCircuitWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.foldBigInt
#print axioms JsProof.Test262.CallbackScripts.Controls.foldBigIntWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.invalidNumericLength
#print axioms JsProof.Test262.CallbackScripts.Controls.invalidNumericLengthWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.missingSeed
#print axioms JsProof.Test262.CallbackScripts.Controls.missingSeedWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.emptyInvalidCall
#print axioms JsProof.Test262.CallbackScripts.Controls.emptyInvalidCallWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.convertFailure
#print axioms JsProof.Test262.CallbackScripts.Controls.convertFailureWrong
#print axioms JsProof.Test262.CallbackScripts.Controls.oversizedResult
#print axioms JsProof.Test262.CallbackScripts.Controls.oversizedResultWrong

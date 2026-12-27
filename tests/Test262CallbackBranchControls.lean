import Test262CallbackBranch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem tookElse : checked r#"function callbackfn(val){if(val===0){return false;}else{return true;}}assert.sameValue([1].every(callbackfn),true);"# = some true := by kernel_rfl

theorem tookElseWrong : checked r#"function callbackfn(val){if(val===0){return false;}else{return true;}}assert.sameValue([1].every(callbackfn),false);"# = some false := by kernel_rfl

theorem ifOnly : checked r#"var called=0;function callbackfn(val){if(val)called++;}[0,1,0,2].forEach(callbackfn);assert.sameValue(called,2);"# = some true := by kernel_rfl

theorem ifOnlyWrong : checked r#"var called=0;function callbackfn(val){if(val)called++;}[0,1,0,2].forEach(callbackfn);assert.sameValue(called,4);"# = some false := by kernel_rfl

theorem nested : checked r#"function callbackfn(val,idx){if(val>0)if(idx===0)return true;else return false;return true;}assert.sameValue([1,1].every(callbackfn),false);"# = some true := by kernel_rfl

theorem nestedWrong : checked r#"function callbackfn(val,idx){if(val>0)if(idx===0)return true;else return false;return true;}assert.sameValue([1,1].every(callbackfn),true);"# = some false := by kernel_rfl

theorem elseIf : checked r#"function callbackfn(val,idx){if(!val)return false;else if(idx===1)return true;else return false;}assert.sameValue([1,1].findIndex(callbackfn),1);"# = some true := by kernel_rfl

theorem elseIfWrong : checked r#"function callbackfn(val,idx){if(!val)return false;else if(idx===1)return true;else return false;}assert.sameValue([1,1].findIndex(callbackfn),0);"# = some false := by kernel_rfl

theorem noFallthrough : checked r#"var called=0;function callbackfn(val){if(val)return;called++;}[1].forEach(callbackfn);assert.sameValue(called,0);"# = some true := by kernel_rfl

theorem noFallthroughWrong : checked r#"var called=0;function callbackfn(val){if(val)return;called++;}[1].forEach(callbackfn);assert.sameValue(called,1);"# = some false := by kernel_rfl

theorem afterGuard : checked r#"var called=0;function callbackfn(val){if(val){called++;}called++;}[1].forEach(callbackfn);assert.sameValue(called,2);"# = some true := by kernel_rfl

theorem afterGuardWrong : checked r#"var called=0;function callbackfn(val){if(val){called++;}called++;}[1].forEach(callbackfn);assert.sameValue(called,1);"# = some false := by kernel_rfl

theorem fallOff : checked r#"function callbackfn(val){if(val)return true;}var newArr=[0,1].map(callbackfn);assert.sameValue(newArr[1],true);assert.sameValue(newArr[0],undefined);"# = some true := by kernel_rfl

theorem fallOffWrong : checked r#"function callbackfn(val){if(val)return true;}var newArr=[0,1].map(callbackfn);assert.sameValue(newArr[1],true);assert.sameValue(newArr[0],false);"# = some false := by kernel_rfl

theorem noDeadRead : checked r#"var arr=[1];Object.defineProperty(arr,"1",{get:function(){throw new Error();}});function callbackfn(val,idx,obj){if(idx===0)return true;return obj[1];}assert.sameValue(arr.some(callbackfn),true);"# = some true := by kernel_rfl

theorem noDeadReadWrong : checked r#"var arr=[1];Object.defineProperty(arr,"1",{get:function(){throw new Error();}});function callbackfn(val,idx,obj){if(idx===0)return true;return obj[1];}assert.sameValue(arr.some(callbackfn),false);"# = some false := by kernel_rfl

theorem observeEffects : checked r#"var calls=0;var arr=[0];Object.defineProperty(arr,"1",{get:function(){calls++;return true;}});function callbackfn(val,idx,obj){if(obj[1])return calls===1;return false;}assert.sameValue(arr.some(callbackfn),true);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem observeEffectsWrong : checked r#"var calls=0;var arr=[0];Object.defineProperty(arr,"1",{get:function(){calls++;return true;}});function callbackfn(val,idx,obj){if(obj[1])return calls===1;return false;}assert.sameValue(arr.some(callbackfn),true);assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem throwBeforeTail : checked r#"var called=0;function callbackfn(val){if(val){called++;throw new RangeError();}called++;}assert.throws(RangeError,function(){[1,1].forEach(callbackfn);});assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem throwBeforeTailWrong : checked r#"var called=0;function callbackfn(val){if(val){called++;throw new RangeError();}called++;}assert.throws(RangeError,function(){[1,1].forEach(callbackfn);});assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem throwAfterMutation : checked r#"var arr=[0,1];function callbackfn(val,idx,obj){if(idx===0){obj[1]=7;}if(val===7)throw new Error();}assert.throws(Error,function(){arr.map(callbackfn);});assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem throwAfterMutationWrong : checked r#"var arr=[0,1];function callbackfn(val,idx,obj){if(idx===0){obj[1]=7;}if(val===7)throw new Error();}assert.throws(Error,function(){arr.map(callbackfn);});assert.sameValue(arr[1],1);"# = some false := by kernel_rfl

theorem findSkipsTail : checked r#"var called=0;function callbackfn(val,idx){called++;if(idx===1)return true;return false;}assert.sameValue([1,,3].findIndex(callbackfn),1);assert.sameValue(called,2);"# = some true := by kernel_rfl

theorem findSkipsTailWrong : checked r#"var called=0;function callbackfn(val,idx){called++;if(idx===1)return true;return false;}assert.sameValue([1,,3].findIndex(callbackfn),1);assert.sameValue(called,3);"# = some false := by kernel_rfl

theorem findLastMissing : checked r#"function callbackfn(val,idx){if(val===undefined)return true;return false;}assert.sameValue([,1,,2].findLastIndex(callbackfn),2);"# = some true := by kernel_rfl

theorem findLastMissingWrong : checked r#"function callbackfn(val,idx){if(val===undefined)return true;return false;}assert.sameValue([,1,,2].findLastIndex(callbackfn),0);"# = some false := by kernel_rfl

theorem shrinkMidway : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;if(idx===0){obj.length=1;}}arr.forEach(callbackfn);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem shrinkMidwayWrong : checked r#"var arr=[1,2];var called=0;function callbackfn(val,idx,obj){called++;if(idx===0){obj.length=1;}}arr.forEach(callbackfn);assert.sameValue(called,2);"# = some false := by kernel_rfl

theorem revealInherited : checked r#"Array.prototype[1]=7;var arr=[1,2];function callbackfn(val,idx,obj){if(idx===0){delete obj[1];return false;}return val===7;}assert.sameValue(arr.some(callbackfn),true);"# = some true := by kernel_rfl

theorem revealInheritedWrong : checked r#"Array.prototype[1]=7;var arr=[1,2];function callbackfn(val,idx,obj){if(idx===0){delete obj[1];return false;}return val===7;}assert.sameValue(arr.some(callbackfn),false);"# = some false := by kernel_rfl

theorem storeOldValue : checked r#"var arr=[1,2];function callbackfn(val,idx,obj){if(idx===1){obj[1]=7;return true;}return false;}var res=arr.filter(callbackfn);assert.sameValue(arr[1],7);assert.sameValue(res[0],2);"# = some true := by kernel_rfl

theorem storeOldValueWrong : checked r#"var arr=[1,2];function callbackfn(val,idx,obj){if(idx===1){obj[1]=7;return true;}return false;}var res=arr.filter(callbackfn);assert.sameValue(arr[1],7);assert.sameValue(res[0],7);"# = some false := by kernel_rfl

theorem foldPrevious : checked r#"function callbackfn(prevVal,curVal,idx){if(idx===1)return prevVal+curVal;return prevVal;}assert.sameValue([1,3,7].reduce(callbackfn),4);"# = some true := by kernel_rfl

theorem foldPreviousWrong : checked r#"function callbackfn(prevVal,curVal,idx){if(idx===1)return prevVal+curVal;return prevVal;}assert.sameValue([1,3,7].reduce(callbackfn),11);"# = some false := by kernel_rfl

theorem foldLast : checked r#"function callbackfn(prevVal,curVal,idx){if(idx===1)return prevVal+curVal;return prevVal;}assert.sameValue([1,3,7].reduceRight(callbackfn),10);"# = some true := by kernel_rfl

theorem foldLastWrong : checked r#"function callbackfn(prevVal,curVal,idx){if(idx===1)return prevVal+curVal;return prevVal;}assert.sameValue([1,3,7].reduceRight(callbackfn),11);"# = some false := by kernel_rfl

theorem twoBodies : checked r#"function callbackfn(val){if(val)return true;}function callbackfn1(val){return false;}assert.sameValue([1].every(callbackfn),true);assert.sameValue([1].every(callbackfn1),false);"# = some true := by kernel_rfl

theorem twoBodiesWrong : checked r#"function callbackfn(val){if(val)return true;}function callbackfn1(val){return false;}assert.sameValue([1].every(callbackfn),true);assert.sameValue([1].every(callbackfn1),true);"# = some false := by kernel_rfl

theorem formalBeforeOuter : checked r#"var x=0;function callbackfn(x){if(x)return true;return false;}assert.sameValue([1].every(callbackfn),true);assert.sameValue(x,0);"# = some true := by kernel_rfl

theorem formalBeforeOuterWrong : checked r#"var x=0;function callbackfn(x){if(x)return true;return false;}assert.sameValue([1].every(callbackfn),true);assert.sameValue(x,1);"# = some false := by kernel_rfl

theorem hoistedConditional : checked r#"var result=[3].find(callbackfn);function callbackfn(val){if(val===3)return true;return false;}assert.sameValue(result,3);"# = some true := by kernel_rfl

theorem hoistedConditionalWrong : checked r#"var result=[3].find(callbackfn);function callbackfn(val){if(val===3)return true;return false;}assert.sameValue(result,undefined);"# = some false := by kernel_rfl

end JsProof.Test262.BranchScripts.Controls

#print axioms JsProof.Test262.BranchScripts.Controls.tookElse
#print axioms JsProof.Test262.BranchScripts.Controls.tookElseWrong
#print axioms JsProof.Test262.BranchScripts.Controls.ifOnly
#print axioms JsProof.Test262.BranchScripts.Controls.ifOnlyWrong
#print axioms JsProof.Test262.BranchScripts.Controls.nested
#print axioms JsProof.Test262.BranchScripts.Controls.nestedWrong
#print axioms JsProof.Test262.BranchScripts.Controls.elseIf
#print axioms JsProof.Test262.BranchScripts.Controls.elseIfWrong
#print axioms JsProof.Test262.BranchScripts.Controls.noFallthrough
#print axioms JsProof.Test262.BranchScripts.Controls.noFallthroughWrong
#print axioms JsProof.Test262.BranchScripts.Controls.afterGuard
#print axioms JsProof.Test262.BranchScripts.Controls.afterGuardWrong
#print axioms JsProof.Test262.BranchScripts.Controls.fallOff
#print axioms JsProof.Test262.BranchScripts.Controls.fallOffWrong
#print axioms JsProof.Test262.BranchScripts.Controls.noDeadRead
#print axioms JsProof.Test262.BranchScripts.Controls.noDeadReadWrong
#print axioms JsProof.Test262.BranchScripts.Controls.observeEffects
#print axioms JsProof.Test262.BranchScripts.Controls.observeEffectsWrong
#print axioms JsProof.Test262.BranchScripts.Controls.throwBeforeTail
#print axioms JsProof.Test262.BranchScripts.Controls.throwBeforeTailWrong
#print axioms JsProof.Test262.BranchScripts.Controls.throwAfterMutation
#print axioms JsProof.Test262.BranchScripts.Controls.throwAfterMutationWrong
#print axioms JsProof.Test262.BranchScripts.Controls.findSkipsTail
#print axioms JsProof.Test262.BranchScripts.Controls.findSkipsTailWrong
#print axioms JsProof.Test262.BranchScripts.Controls.findLastMissing
#print axioms JsProof.Test262.BranchScripts.Controls.findLastMissingWrong
#print axioms JsProof.Test262.BranchScripts.Controls.shrinkMidway
#print axioms JsProof.Test262.BranchScripts.Controls.shrinkMidwayWrong
#print axioms JsProof.Test262.BranchScripts.Controls.revealInherited
#print axioms JsProof.Test262.BranchScripts.Controls.revealInheritedWrong
#print axioms JsProof.Test262.BranchScripts.Controls.storeOldValue
#print axioms JsProof.Test262.BranchScripts.Controls.storeOldValueWrong
#print axioms JsProof.Test262.BranchScripts.Controls.foldPrevious
#print axioms JsProof.Test262.BranchScripts.Controls.foldPreviousWrong
#print axioms JsProof.Test262.BranchScripts.Controls.foldLast
#print axioms JsProof.Test262.BranchScripts.Controls.foldLastWrong
#print axioms JsProof.Test262.BranchScripts.Controls.twoBodies
#print axioms JsProof.Test262.BranchScripts.Controls.twoBodiesWrong
#print axioms JsProof.Test262.BranchScripts.Controls.formalBeforeOuter
#print axioms JsProof.Test262.BranchScripts.Controls.formalBeforeOuterWrong
#print axioms JsProof.Test262.BranchScripts.Controls.hoistedConditional
#print axioms JsProof.Test262.BranchScripts.Controls.hoistedConditionalWrong

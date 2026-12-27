import Test262Sort
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.AccessorControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem boundaryInt : checked r#"function f(x,y){return x-y;}var a=[4503599627370496,-4503599627370496];a.sort(f);assert.sameValue(a[0],-4503599627370496);"# = some true := by kernel_rfl

theorem boundaryIntWrong : checked r#"function f(x,y){return x-y;}var a=[4503599627370496,-4503599627370496];a.sort(f);assert.sameValue(a[0],4503599627370496);"# = some false := by kernel_rfl

theorem numericFraction : checked r#"var x=[11.2,2,10.5];x.sort();assert.sameValue(x[1],11.2);"# = some true := by kernel_rfl

theorem numericFractionWrong : checked r#"var x=[11.2,2,10.5];x.sort();assert.sameValue(x[1],2);"# = some false := by kernel_rfl

theorem minusInfinity : checked r#"var x=[NaN,Infinity,-Infinity,0];x.sort();assert.sameValue(x[0],-Infinity);"# = some true := by kernel_rfl

theorem minusInfinityWrong : checked r#"var x=[NaN,Infinity,-Infinity,0];x.sort();assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem notNumber : checked r#"var x=[NaN,Infinity,-Infinity,0];x.sort();assert.sameValue(x[3],NaN);"# = some true := by kernel_rfl

theorem notNumberWrong : checked r#"var x=[NaN,Infinity,-Infinity,0];x.sort();assert.sameValue(x[3],Infinity);"# = some false := by kernel_rfl

theorem undefinedWord : checked r#"var x=[undefined,'z','undefined'];x.sort();assert.sameValue(x[2],undefined);"# = some true := by kernel_rfl

theorem undefinedWordWrong : checked r#"var x=[undefined,'z','undefined'];x.sort();assert.sameValue(x[2],'undefined');"# = some false := by kernel_rfl

theorem emptyLike : checked r#"var x={length:-1,0:2,1:1};Array.prototype.sort.call(x);assert.sameValue(x[0],2);"# = some true := by kernel_rfl

theorem emptyLikeWrong : checked r#"var x={length:-1,0:2,1:1};Array.prototype.sort.call(x);assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem textLength : checked r#"var x={length:'2',0:2,1:1};Array.prototype.sort.call(x);assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem textLengthWrong : checked r#"var x={length:'2',0:2,1:1};Array.prototype.sort.call(x);assert.sameValue(x[0],2);"# = some false := by kernel_rfl

theorem fractionLength : checked r#"var x={length:2.5,0:4,1:2,2:1};Array.prototype.sort.call(x);assert.sameValue(x[0],2);"# = some true := by kernel_rfl

theorem fractionLengthWrong : checked r#"var x={length:2.5,0:4,1:2,2:1};Array.prototype.sort.call(x);assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem borrowObject : checked r#"var x={length:3,0:4,2:1};x.sort=Array.prototype.sort;x.sort();assert.sameValue(x.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem borrowObjectWrong : checked r#"var x={length:3,0:4,2:1};x.sort=Array.prototype.sort;x.sort();assert.sameValue(x.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem borrowArray : checked r#"var x={length:2,0:4,1:1};var y=[].toSorted.call(x);assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem borrowArrayWrong : checked r#"var x={length:2,0:4,1:1};var y=[].toSorted.call(x);assert.sameValue(y[0],4);"# = some false := by kernel_rfl

theorem frozen : checked r#"var x=Object.freeze([4,1]);var y=x.toSorted();assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem frozenWrong : checked r#"var x=Object.freeze([4,1]);var y=x.toSorted();assert.sameValue(y[0],4);"# = some false := by kernel_rfl

theorem sensitivity : checked r#"var x=[2,1];var y=x;var copy=x.toSorted();assert.sameValue(y[0],2);"# = some true := by kernel_rfl

theorem sensitivityWrong : checked r#"var x=[2,1];var y=x;var copy=x.toSorted();assert.sameValue(y[0],1);"# = some false := by kernel_rfl

theorem ignoredComparison : checked r#"var x=[2,1];x.sort(undefined,44);assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem ignoredComparisonWrong : checked r#"var x=[2,1];x.sort(undefined,44);assert.sameValue(x[0],2);"# = some false := by kernel_rfl

theorem overArrayLimit : checked r#"var x={length:4294967296};assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});assert.sameValue(x.length,4294967296);"# = some true := by kernel_rfl

theorem overArrayLimitWrong : checked r#"var x={length:4294967296};assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});assert.sameValue(x.length,4294967295);"# = some false := by kernel_rfl

theorem getterKeepsPrevious : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x[0]=9;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[1],4);"# = some true := by kernel_rfl

theorem getterKeepsPreviousWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x[0]=9;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[1],9);"# = some false := by kernel_rfl

theorem getterChangesSuccessor : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x[2]=9;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],4);"# = some true := by kernel_rfl

theorem getterChangesSuccessorWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x[2]=9;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem getterPush : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.push(6);return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[3],6);"# = some true := by kernel_rfl

theorem getterPushWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.push(6);return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[3],undefined);"# = some false := by kernel_rfl

theorem getterPop : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.pop();return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,2);"# = some true := by kernel_rfl

theorem getterPopWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.pop();return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some false := by kernel_rfl

theorem getterShrink : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.length=x.length-1;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,2);"# = some true := by kernel_rfl

theorem getterShrinkWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){x.length=x.length-1;return this.foo;},set(v){this.foo=v;}});x.sort();assert.sameValue(x.length,3);"# = some false := by kernel_rfl

end JsProof.Test262.SortScripts.AccessorControls

#print axioms JsProof.Test262.SortScripts.AccessorControls.boundaryInt
#print axioms JsProof.Test262.SortScripts.AccessorControls.boundaryIntWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.numericFraction
#print axioms JsProof.Test262.SortScripts.AccessorControls.numericFractionWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.minusInfinity
#print axioms JsProof.Test262.SortScripts.AccessorControls.minusInfinityWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.notNumber
#print axioms JsProof.Test262.SortScripts.AccessorControls.notNumberWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.undefinedWord
#print axioms JsProof.Test262.SortScripts.AccessorControls.undefinedWordWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.emptyLike
#print axioms JsProof.Test262.SortScripts.AccessorControls.emptyLikeWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.textLength
#print axioms JsProof.Test262.SortScripts.AccessorControls.textLengthWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.fractionLength
#print axioms JsProof.Test262.SortScripts.AccessorControls.fractionLengthWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.borrowObject
#print axioms JsProof.Test262.SortScripts.AccessorControls.borrowObjectWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.borrowArray
#print axioms JsProof.Test262.SortScripts.AccessorControls.borrowArrayWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.frozen
#print axioms JsProof.Test262.SortScripts.AccessorControls.frozenWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.sensitivity
#print axioms JsProof.Test262.SortScripts.AccessorControls.sensitivityWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.ignoredComparison
#print axioms JsProof.Test262.SortScripts.AccessorControls.ignoredComparisonWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.overArrayLimit
#print axioms JsProof.Test262.SortScripts.AccessorControls.overArrayLimitWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterKeepsPrevious
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterKeepsPreviousWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterChangesSuccessor
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterChangesSuccessorWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterPush
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterPushWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterPop
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterPopWrong
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterShrink
#print axioms JsProof.Test262.SortScripts.AccessorControls.getterShrinkWrong

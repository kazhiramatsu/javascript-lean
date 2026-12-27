import Test262SortSplit
import Test262Reflexivity

/-! A failed parse or an exhausted interpreter never proves an assertion.
The include mode is an explicit input and is checked independently. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.Limits

private def run (mode : Bool) (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let ss ← parse ts
  return check mode ss

theorem overBudget : run false r#"var x=new Array(257);x.sort();assert.sameValue(x.length,257);"# = some false := by kernel_rfl

theorem silentBudget : run false r#"var x=new Array(257);assert.throws(TypeError,function(){x.toSorted();});"# = some false := by kernel_rfl

theorem hugeBudget : run false r#"var x={length:9007199254740991};assert.throws(RangeError,function(){Array.prototype.sort.call(x);});"# = some false := by kernel_rfl

theorem argumentFailure : run false r#"var x=[];var y={};Object.defineProperty(y,'0',{get(){throw new Error();}});assert.throws(Error,function(){x.sort(y[0]);});"# = some false := by kernel_rfl

theorem nonintegerSubtraction : run false r#"function f(a,b){return a-b;}var x=[0.25,1];x.sort(f);assert.sameValue(x[0],0.25);"# = some false := by kernel_rfl

theorem infiniteDifference : run false r#"function f(a,b){return a-b;}var x=[Infinity,1];x.sort(f);assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem missingComparison : run false r#"function f(a,b){return a-b;}var x=[NaN,1];x.sort(f);assert.sameValue(x[0],NaN);"# = some false := by kernel_rfl

theorem inexactInput : run false r#"function f(a,b){return a-b;}var x=[4503599627370497,1];x.sort(f);assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem numericTextInput : run false r#"function f(a,b){return a-b;}var x=['20',1];x.sort(f);assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem symbolInput : run false r#"var x=[Symbol(),1];assert.throws(TypeError,function(){x.sort();});"# = some false := by kernel_rfl

theorem coercibleObject : run false r#"var x=[{},1];x.sort();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem receiverTooEarly : run false r#"x.sort();const x=[];assert.sameValue(x.length,0);"# = some false := by kernel_rfl

theorem badClosure : run false r#"var x=[1,2];x.sort(f);function f(a,b){return a-b;}assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem undeclared : run false r#"var x=[];x.sort(y);assert.sameValue(x.length,0);"# = some false := by kernel_rfl

theorem overflowCall : run false r#"var x={length:9007199254740991};Array.prototype.sort.call(x);assert.sameValue(x.length,9007199254740991);"# = some false := by kernel_rfl

theorem noOracle : run false r#"[].sort();"# = some false := by kernel_rfl

theorem unused : run false r#"assert.sameValue(1,1);"# = some false := by kernel_rfl

theorem hiddenReentry : run false r#"var x=[4,,1];Object.defineProperty(x,'1',{get(){x[1]=1;return 1;},set(v){this.foo=v;}});x.sort();assert.sameValue(x[0],1);"# = some false := by kernel_rfl

theorem noCompareMode : run false r#"var x=[1,2];x.sort();assert.sameValue(x[0],1);"# = some true ∧
    run true r#"var x=[1,2];x.sort();assert.sameValue(x[0],1);"# = some false := by
  constructor <;> kernel_rfl

theorem needCompareMode : run true r#"var x=[1,2];x.sort();assert.compareArray(x,[1,2]);"# = some true ∧
    run false r#"var x=[1,2];x.sort();assert.compareArray(x,[1,2]);"# = some false := by
  constructor <;> kernel_rfl

theorem hugeEarlyError : run false r#"var x={length:9007199254740991};Object.defineProperty(x,0,{get(){throw new Error();}});assert.throws(Error,function(){Array.prototype.sort.call(x);});"# = some true ∧
    run true r#"var x={length:9007199254740991};Object.defineProperty(x,0,{get(){throw new Error();}});assert.throws(Error,function(){Array.prototype.sort.call(x);});"# = some false := by
  constructor <;> kernel_rfl

theorem oversizedCopy : run false r#"var x={length:9007199254740991};Object.defineProperty(x,0,{get(){throw new Error();}});assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});"# = some true ∧
    run true r#"var x={length:9007199254740991};Object.defineProperty(x,0,{get(){throw new Error();}});assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});"# = some false := by
  constructor <;> kernel_rfl

theorem argumentIgnoredAfterEffect : run false r#"var x=[2,1];var y={};Object.defineProperty(y,0,{get(){x[1]=3;return 1;}});x.sort(undefined,y[0]);assert.sameValue(x[0],2);"# = some true ∧
    run true r#"var x=[2,1];var y={};Object.defineProperty(y,0,{get(){x[1]=3;return 1;}});x.sort(undefined,y[0]);assert.sameValue(x[0],2);"# = some false := by
  constructor <;> kernel_rfl

theorem setterInterrupted : run false r#"var x=[4,,1];Object.defineProperty(x,1,{get(){return 3;},set(v){x[0]=2;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[0],2);assert.sameValue(x[2],1);"# = some true ∧
    run true r#"var x=[4,,1];Object.defineProperty(x,1,{get(){return 3;},set(v){x[0]=2;throw new Error();}});assert.throws(Error,function(){x.sort();});assert.sameValue(x[0],2);assert.sameValue(x[2],1);"# = some false := by
  constructor <;> kernel_rfl

theorem primitiveOmitted : run true r#"assert.compareArray([undefined,1,0].toSorted(),[0,1,undefined]);"# = some true ∧
    run false r#"assert.compareArray([undefined,1,0].toSorted(),[0,1,undefined]);"# = some false := by
  constructor <;> kernel_rfl

end JsProof.Test262.SortScripts.Limits

#print axioms JsProof.Test262.SortScripts.Limits.overBudget
#print axioms JsProof.Test262.SortScripts.Limits.silentBudget
#print axioms JsProof.Test262.SortScripts.Limits.hugeBudget
#print axioms JsProof.Test262.SortScripts.Limits.argumentFailure
#print axioms JsProof.Test262.SortScripts.Limits.nonintegerSubtraction
#print axioms JsProof.Test262.SortScripts.Limits.infiniteDifference
#print axioms JsProof.Test262.SortScripts.Limits.missingComparison
#print axioms JsProof.Test262.SortScripts.Limits.inexactInput
#print axioms JsProof.Test262.SortScripts.Limits.numericTextInput
#print axioms JsProof.Test262.SortScripts.Limits.symbolInput
#print axioms JsProof.Test262.SortScripts.Limits.coercibleObject
#print axioms JsProof.Test262.SortScripts.Limits.receiverTooEarly
#print axioms JsProof.Test262.SortScripts.Limits.badClosure
#print axioms JsProof.Test262.SortScripts.Limits.undeclared
#print axioms JsProof.Test262.SortScripts.Limits.overflowCall
#print axioms JsProof.Test262.SortScripts.Limits.noOracle
#print axioms JsProof.Test262.SortScripts.Limits.unused
#print axioms JsProof.Test262.SortScripts.Limits.hiddenReentry
#print axioms JsProof.Test262.SortScripts.Limits.noCompareMode
#print axioms JsProof.Test262.SortScripts.Limits.needCompareMode
#print axioms JsProof.Test262.SortScripts.Limits.hugeEarlyError
#print axioms JsProof.Test262.SortScripts.Limits.oversizedCopy
#print axioms JsProof.Test262.SortScripts.Limits.argumentIgnoredAfterEffect
#print axioms JsProof.Test262.SortScripts.Limits.setterInterrupted
#print axioms JsProof.Test262.SortScripts.Limits.primitiveOmitted

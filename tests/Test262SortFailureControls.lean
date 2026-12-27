import Test262Sort
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.FailureControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem readonlyPartial : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;}});assert.throws(TypeError,function(){x.sort();});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem readonlyPartialWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;}});assert.throws(TypeError,function(){x.sort();});assert.sameValue(x[0],4);"# = some false := by kernel_rfl

theorem copyBypassesSetter : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){throw new Error();}});var y=x.toSorted();assert.sameValue(y[1],2);"# = some true := by kernel_rfl

theorem copyBypassesSetterWrong : checked r#"const x=[4,,1];Object.defineProperty(x,'1',{get(){return 2;},set(v){throw new Error();}});var y=x.toSorted();assert.sameValue(y[1],4);"# = some false := by kernel_rfl

theorem sizeBeforeGet : checked r#"var x={length:4294967296};Object.defineProperty(x,'0',{get(){throw new Error();}});assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});assert.sameValue(x.length,4294967296);"# = some true := by kernel_rfl

theorem sizeBeforeGetWrong : checked r#"var x={length:4294967296};Object.defineProperty(x,'0',{get(){throw new Error();}});assert.throws(RangeError,function(){Array.prototype.toSorted.call(x);});assert.sameValue(x.length,4294967295);"# = some false := by kernel_rfl

theorem compareBeforeLength : checked r#"var x={};Object.defineProperty(x,'length',{get(){throw new Error();}});assert.throws(TypeError,function(){Array.prototype.sort.call(x,null);});assert.sameValue(x.hasOwnProperty('length'),true);"# = some true := by kernel_rfl

theorem compareBeforeLengthWrong : checked r#"var x={};Object.defineProperty(x,'length',{get(){throw new Error();}});assert.throws(TypeError,function(){Array.prototype.sort.call(x,null);});assert.sameValue(x.hasOwnProperty('length'),false);"# = some false := by kernel_rfl

theorem argEffects : checked r#"var x=[3,1];var y={};Object.defineProperty(y,'0',{get(){x[0]=6;return 0;}});x.sort(undefined,y[0]);assert.sameValue(x[1],6);"# = some true := by kernel_rfl

theorem argEffectsWrong : checked r#"var x=[3,1];var y={};Object.defineProperty(y,'0',{get(){x[0]=6;return 0;}});x.sort(undefined,y[0]);assert.sameValue(x[1],3);"# = some false := by kernel_rfl

theorem compareThroughHole : checked r#"const x=[,2,,1];Array.prototype[2]=8;const y=x.toSorted();assert.sameValue(y[2],8);"# = some true := by kernel_rfl

theorem compareThroughHoleWrong : checked r#"const x=[,2,,1];Array.prototype[2]=8;const y=x.toSorted();assert.sameValue(y[2],undefined);"# = some false := by kernel_rfl

theorem toSortedCompare : checked r#"var x=[4,undefined,,1];assert.compareArray(x.toSorted(),[1,4,undefined,undefined]);"# = some true := by kernel_rfl

theorem toSortedCompareWrong : checked r#"var x=[4,undefined,,1];assert.compareArray(x.toSorted(),[1,undefined,4,undefined]);"# = some false := by kernel_rfl

theorem defaultComparator : checked r#"var x=[23,6,100,18,2];assert.compareArray(x.sort(),[100,18,2,23,6]);"# = some true := by kernel_rfl

theorem defaultComparatorWrong : checked r#"var x=[23,6,100,18,2];assert.compareArray(x.sort(),[2,6,18,23,100]);"# = some false := by kernel_rfl

theorem numericComparator : checked r#"function f(a,b){return a-b;}assert.compareArray([23,6,100,18,2].toSorted(f),[2,6,18,23,100]);"# = some true := by kernel_rfl

theorem numericComparatorWrong : checked r#"function f(a,b){return a-b;}assert.compareArray([23,6,100,18,2].toSorted(f),[100,18,2,23,6]);"# = some false := by kernel_rfl

theorem stableAcrossTypes : checked r#"var x=[2,'2',true,'true',2];assert.compareArray(x.toSorted(),[2,'2',2,true,'true']);"# = some true := by kernel_rfl

theorem stableAcrossTypesWrong : checked r#"var x=[2,'2',true,'true',2];assert.compareArray(x.toSorted(),[2,2,'2',true,'true']);"# = some false := by kernel_rfl

theorem nullComparator : checked r#"assert.throws(TypeError,function(){[].sort(null);});"# = some true := by kernel_rfl

theorem nullComparatorWrong : checked r#"assert.throws(RangeError,function(){[].sort(null);});"# = some false := by kernel_rfl

theorem objectComparator : checked r#"assert.throws(TypeError,function(){[].toSorted({});});"# = some true := by kernel_rfl

theorem objectComparatorWrong : checked r#"assert.throws(RangeError,function(){[].toSorted({});});"# = some false := by kernel_rfl

theorem notCallable : checked r#"assert.throws(TypeError,function(){[1].sort(3);});"# = some true := by kernel_rfl

theorem notCallableWrong : checked r#"assert.throws(Error,function(){[1].sort(3);});"# = some false := by kernel_rfl

theorem frozenSort : checked r#"var x=Object.freeze([2,1]);assert.throws(TypeError,function(){x.sort();});"# = some true := by kernel_rfl

theorem frozenSortWrong : checked r#"var x=Object.freeze([2,1]);assert.throws(RangeError,function(){x.sort();});"# = some false := by kernel_rfl

theorem tooLong : checked r#"assert.throws(RangeError,function(){Array.prototype.toSorted.call({length:4294967296});});"# = some true := by kernel_rfl

theorem tooLongWrong : checked r#"assert.throws(TypeError,function(){Array.prototype.toSorted.call({length:4294967296});});"# = some false := by kernel_rfl

theorem nullReceiver : checked r#"assert.throws(TypeError,function(){Array.prototype.toSorted.call(null);});"# = some true := by kernel_rfl

theorem nullReceiverWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.toSorted.call(null);});"# = some false := by kernel_rfl

theorem undefReceiver : checked r#"assert.throws(TypeError,function(){Array.prototype.sort.call(undefined);});"# = some true := by kernel_rfl

theorem undefReceiverWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.sort.call(undefined);});"# = some false := by kernel_rfl

end JsProof.Test262.SortScripts.FailureControls

#print axioms JsProof.Test262.SortScripts.FailureControls.readonlyPartial
#print axioms JsProof.Test262.SortScripts.FailureControls.readonlyPartialWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.copyBypassesSetter
#print axioms JsProof.Test262.SortScripts.FailureControls.copyBypassesSetterWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.sizeBeforeGet
#print axioms JsProof.Test262.SortScripts.FailureControls.sizeBeforeGetWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.compareBeforeLength
#print axioms JsProof.Test262.SortScripts.FailureControls.compareBeforeLengthWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.argEffects
#print axioms JsProof.Test262.SortScripts.FailureControls.argEffectsWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.compareThroughHole
#print axioms JsProof.Test262.SortScripts.FailureControls.compareThroughHoleWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.toSortedCompare
#print axioms JsProof.Test262.SortScripts.FailureControls.toSortedCompareWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.defaultComparator
#print axioms JsProof.Test262.SortScripts.FailureControls.defaultComparatorWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.numericComparator
#print axioms JsProof.Test262.SortScripts.FailureControls.numericComparatorWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.stableAcrossTypes
#print axioms JsProof.Test262.SortScripts.FailureControls.stableAcrossTypesWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.nullComparator
#print axioms JsProof.Test262.SortScripts.FailureControls.nullComparatorWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.objectComparator
#print axioms JsProof.Test262.SortScripts.FailureControls.objectComparatorWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.notCallable
#print axioms JsProof.Test262.SortScripts.FailureControls.notCallableWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.frozenSort
#print axioms JsProof.Test262.SortScripts.FailureControls.frozenSortWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.tooLong
#print axioms JsProof.Test262.SortScripts.FailureControls.tooLongWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.nullReceiver
#print axioms JsProof.Test262.SortScripts.FailureControls.nullReceiverWrong
#print axioms JsProof.Test262.SortScripts.FailureControls.undefReceiver
#print axioms JsProof.Test262.SortScripts.FailureControls.undefReceiverWrong

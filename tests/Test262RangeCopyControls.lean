import Test262Range
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RangeScripts.CopyControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem reversedDense : checked r#"let x=[0,,2];let arr=x.toReversed();assert.sameValue(arr.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem reversedDenseWrong : checked r#"let x=[0,,2];let arr=x.toReversed();assert.sameValue(arr.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem reversedOriginal : checked r#"let x=[0,,2];let arr=x.toReversed();assert.sameValue(x.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem reversedOriginalWrong : checked r#"let x=[0,,2];let arr=x.toReversed();assert.sameValue(x.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem reversedOrder : checked r#"var x=[0,1];Object.defineProperty(x,'1',{get:function(){x[0]=7;return 1;}});var arr=x.toReversed();assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem reversedOrderWrong : checked r#"var x=[0,1];Object.defineProperty(x,'1',{get:function(){x[0]=7;return 1;}});var arr=x.toReversed();assert.sameValue(arr[1],0);"# = some false := by kernel_rfl

theorem reversedFresh : checked r#"var x=[];assert.sameValue(x.toReversed() instanceof Array,true);"# = some true := by kernel_rfl

theorem reversedFreshWrong : checked r#"var x=[];assert.sameValue(x.toReversed() instanceof Array,false);"# = some false := by kernel_rfl

theorem reversedInherited : checked r#"var x=[,1];Array.prototype[0]=7;var arr=x.toReversed();assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem reversedInheritedWrong : checked r#"var x=[,1];Array.prototype[0]=7;var arr=x.toReversed();assert.sameValue(arr[1],undefined);"# = some false := by kernel_rfl

theorem splicedDense : checked r#"var x=[0,,2];var arr=x.toSpliced();assert.sameValue(arr.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem splicedDenseWrong : checked r#"var x=[0,,2];var arr=x.toSpliced();assert.sameValue(arr.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem splicedDropEnd : checked r#"var x=[0,1,2];var arr=x.toSpliced(-2);assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem splicedDropEndWrong : checked r#"var x=[0,1,2];var arr=x.toSpliced(-2);assert.sameValue(arr.length,3);"# = some false := by kernel_rfl

theorem splicedNoDelete : checked r#"var x=[0,1,2];var arr=x.toSpliced(1,undefined,8);assert.sameValue(arr.length,4);"# = some true := by kernel_rfl

theorem splicedNoDeleteWrong : checked r#"var x=[0,1,2];var arr=x.toSpliced(1,undefined,8);assert.sameValue(arr.length,2);"# = some false := by kernel_rfl

theorem splicedSkips : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});var arr=x.toSpliced(1,1,7);assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem splicedSkipsWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});var arr=x.toSpliced(1,1,7);assert.sameValue(arr[1],1);"# = some false := by kernel_rfl

theorem splicedUnchanged : checked r#"var x=[0,1,2];var arr=x.toSpliced(1,1,7);assert.sameValue(x[1],1);"# = some true := by kernel_rfl

theorem splicedUnchangedWrong : checked r#"var x=[0,1,2];var arr=x.toSpliced(1,1,7);assert.sameValue(x[1],7);"# = some false := by kernel_rfl

theorem splicedGrowth : checked r#"var arr=[0,1].toSpliced(0,1,7,8);assert.sameValue(arr[2],1);"# = some true := by kernel_rfl

theorem splicedGrowthWrong : checked r#"var arr=[0,1].toSpliced(0,1,7,8);assert.sameValue(arr[2],8);"# = some false := by kernel_rfl

theorem withHole : checked r#"var x=[0,,2];var arr=x.with(-1,7);assert.sameValue(arr.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem withHoleWrong : checked r#"var x=[0,,2];var arr=x.with(-1,7);assert.sameValue(arr.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem withSkips : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});var arr=x.with(1,7);assert.sameValue(arr[1],7);"# = some true := by kernel_rfl

theorem withSkipsWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});var arr=x.with(1,7);assert.sameValue(arr[1],1);"# = some false := by kernel_rfl

theorem withBounds : checked r#"var x=[0,1,2];assert.throws(RangeError,function(){x.with(3,9);});assert.sameValue(x.length,3);"# = some true := by kernel_rfl

theorem withBoundsWrong : checked r#"var x=[0,1,2];assert.throws(RangeError,function(){x.with(3,9);});assert.sameValue(x.length,4);"# = some false := by kernel_rfl

theorem withNegativeBounds : checked r#"var x=[0];assert.throws(RangeError,function(){x.with(-2,9);});assert.sameValue(x[0],0);"# = some true := by kernel_rfl

theorem withNegativeBoundsWrong : checked r#"var x=[0];assert.throws(RangeError,function(){x.with(-2,9);});assert.sameValue(x[0],9);"# = some false := by kernel_rfl

theorem withFrozen : checked r#"var x=Object.freeze([0,1]);var arr=x.with(0,7);assert.sameValue(arr[0],7);"# = some true := by kernel_rfl

theorem withFrozenWrong : checked r#"var x=Object.freeze([0,1]);var arr=x.with(0,7);assert.sameValue(arr[0],0);"# = some false := by kernel_rfl

theorem withIdentity : checked r#"var x=[0,1];var obj={};var arr=x.with(0,obj);assert.sameValue(arr[0],obj);"# = some true := by kernel_rfl

theorem withIdentityWrong : checked r#"var x=[0,1];var obj={};var arr=x.with(0,obj);assert.sameValue(arr[0],x);"# = some false := by kernel_rfl

theorem compareExpectedFirst : checked r#"var x=[0].toReversed();var arr=[0];Object.defineProperty(arr,'0',{get:function(){x[0]=7;return 7;}});assert.compareArray(x,arr);assert.sameValue(x[0],7);"# = some true := by kernel_rfl

theorem compareExpectedFirstWrong : checked r#"var x=[0].toReversed();var arr=[0];Object.defineProperty(arr,'0',{get:function(){x[0]=7;return 7;}});assert.compareArray(x,arr);assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem compareRereads : checked r#"var x=[0,8].toReversed();var arr=[8,9];Object.defineProperty(x,'0',{get:function(){x.length=1;return 8;}});assert.compareArray(x,arr);assert.sameValue(x.length,1);"# = some true := by kernel_rfl

theorem compareRereadsWrong : checked r#"var x=[0,8].toReversed();var arr=[8,9];Object.defineProperty(x,'0',{get:function(){x.length=1;return 8;}});assert.compareArray(x,arr);assert.sameValue(x.length,2);"# = some false := by kernel_rfl

theorem compareLengthFirst : checked r#"var x=[0].toReversed();var obj={0:0,1:7};Object.defineProperty(obj,'length',{get:function(){x[1]=7;return 2;}});assert.compareArray(x,obj);assert.sameValue(x.length,2);"# = some true := by kernel_rfl

theorem compareLengthFirstWrong : checked r#"var x=[0].toReversed();var obj={0:0,1:7};Object.defineProperty(obj,'length',{get:function(){x[1]=7;return 2;}});assert.compareArray(x,obj);assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem getterShort : checked r#"var x=[0,1,2];Object.defineProperty(x,1,{get(){throw new Test262Error();}});var arr=x.with(1,9);assert.sameValue(arr[1],9);"# = some true := by kernel_rfl

theorem getterShortWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,1,{get(){throw new Test262Error();}});var arr=x.with(1,9);assert.sameValue(arr[1],1);"# = some false := by kernel_rfl

theorem getterNew : checked r#"var x=Object.defineProperty([0,1,2],0,{get(){x.length=1;return 9;}});var arr=x.with(1,7);assert.sameValue(arr[2],undefined);"# = some true := by kernel_rfl

theorem getterNewWrong : checked r#"var x=Object.defineProperty([0,1,2],0,{get(){x.length=1;return 9;}});var arr=x.with(1,7);assert.sameValue(arr[2],2);"# = some false := by kernel_rfl

theorem getterExisting : checked r#"var x=[0,1];Object.defineProperty(x,0,{get(){x.length=0;return 8;}});x.reverse();assert.sameValue((0 in x),false);"# = some true := by kernel_rfl

theorem getterExistingWrong : checked r#"var x=[0,1];Object.defineProperty(x,0,{get(){x.length=0;return 8;}});x.reverse();assert.sameValue((0 in x),true);"# = some false := by kernel_rfl

theorem getterExistingDestination : checked r#"var x=[0,1];Object.defineProperty(x,0,{get(){x.length=0;return 8;}});x.reverse();assert.sameValue(x[1],8);"# = some true := by kernel_rfl

theorem getterExistingDestinationWrong : checked r#"var x=[0,1];Object.defineProperty(x,0,{get(){x.length=0;return 8;}});x.reverse();assert.sameValue(x[1],undefined);"# = some false := by kernel_rfl

theorem booleanShadow : checked r#"Boolean.prototype.length=1;Boolean.prototype[0]=5;var arr=[].toReversed.call(false);delete Boolean.prototype.length;assert.sameValue(arr[0],5);"# = some true := by kernel_rfl

theorem booleanShadowWrong : checked r#"Boolean.prototype.length=1;Boolean.prototype[0]=5;var arr=[].toReversed.call(false);delete Boolean.prototype.length;assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem compareNaN : checked r#"assert.compareArray([NaN,-0].toReversed(),[-0,NaN]);"# = some true := by kernel_rfl

theorem compareSignedZero : checked r#"assert.compareArray([NaN,-0].toReversed(),[0,NaN]);"# = some false := by kernel_rfl

theorem compareLength : checked r#"assert.compareArray([0,,2].toSpliced(1,1),[0,2]);"# = some true := by kernel_rfl

theorem compareWrongLength : checked r#"assert.compareArray([0,,2].toSpliced(1,1),[0,2,undefined]);"# = some false := by kernel_rfl

theorem compareNoRead : checked r#"assert.compareArray([1,2].with(1,7),[1,7]);"# = some true := by kernel_rfl

theorem compareWrongOrder : checked r#"assert.compareArray([1,2].with(1,7),[7,1]);"# = some false := by kernel_rfl

theorem compareHoleAsUndefined : checked r#"assert.compareArray([0,,2].reverse(),[2,undefined,0]);"# = some true := by kernel_rfl

theorem compareHoleAsNull : checked r#"assert.compareArray([0,,2].reverse(),[2,null,0]);"# = some false := by kernel_rfl

theorem wrongException : checked r#"assert.throws(TypeError,function(){[].with(0,7);});"# = some false := by kernel_rfl

theorem correctException : checked r#"assert.throws(RangeError,function(){[].with(0,7);});"# = some true := by kernel_rfl

theorem noReceiver : checked r#"assert.throws(TypeError,function(){[].copyWithin.call(null,1);});"# = some true := by kernel_rfl

theorem wrongReceiverError : checked r#"assert.throws(RangeError,function(){[].copyWithin.call(null,1);});"# = some false := by kernel_rfl

theorem symbolError : checked r#"assert.throws(TypeError,function(){[0].at(Symbol(1));});"# = some true := by kernel_rfl

theorem wrongSymbolError : checked r#"assert.throws(RangeError,function(){[0].at(Symbol(1));});"# = some false := by kernel_rfl

end JsProof.Test262.RangeScripts.CopyControls

#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedDense
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedDenseWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedOriginal
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedOriginalWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedOrder
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedOrderWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedFresh
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedFreshWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedInherited
#print axioms JsProof.Test262.RangeScripts.CopyControls.reversedInheritedWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedDense
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedDenseWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedDropEnd
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedDropEndWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedNoDelete
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedNoDeleteWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedSkips
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedSkipsWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedUnchanged
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedUnchangedWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedGrowth
#print axioms JsProof.Test262.RangeScripts.CopyControls.splicedGrowthWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withHole
#print axioms JsProof.Test262.RangeScripts.CopyControls.withHoleWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withSkips
#print axioms JsProof.Test262.RangeScripts.CopyControls.withSkipsWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withBounds
#print axioms JsProof.Test262.RangeScripts.CopyControls.withBoundsWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withNegativeBounds
#print axioms JsProof.Test262.RangeScripts.CopyControls.withNegativeBoundsWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withFrozen
#print axioms JsProof.Test262.RangeScripts.CopyControls.withFrozenWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.withIdentity
#print axioms JsProof.Test262.RangeScripts.CopyControls.withIdentityWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareExpectedFirst
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareExpectedFirstWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareRereads
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareRereadsWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareLengthFirst
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareLengthFirstWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterShort
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterShortWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterNew
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterNewWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterExisting
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterExistingWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterExistingDestination
#print axioms JsProof.Test262.RangeScripts.CopyControls.getterExistingDestinationWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.booleanShadow
#print axioms JsProof.Test262.RangeScripts.CopyControls.booleanShadowWrong
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareNaN
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareSignedZero
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareLength
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareWrongLength
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareNoRead
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareWrongOrder
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareHoleAsUndefined
#print axioms JsProof.Test262.RangeScripts.CopyControls.compareHoleAsNull
#print axioms JsProof.Test262.RangeScripts.CopyControls.wrongException
#print axioms JsProof.Test262.RangeScripts.CopyControls.correctException
#print axioms JsProof.Test262.RangeScripts.CopyControls.noReceiver
#print axioms JsProof.Test262.RangeScripts.CopyControls.wrongReceiverError
#print axioms JsProof.Test262.RangeScripts.CopyControls.symbolError
#print axioms JsProof.Test262.RangeScripts.CopyControls.wrongSymbolError

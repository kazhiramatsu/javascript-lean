import Test262Range
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RangeScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem atNegative : checked r#"var x=[0,1,2];assert.sameValue(x.at(-1),2);"# = some true := by kernel_rfl

theorem atNegativeWrong : checked r#"var x=[0,1,2];assert.sameValue(x.at(-1),0);"# = some false := by kernel_rfl

theorem atBeyond : checked r#"var x=[0,1];assert.sameValue(x.at(Infinity),undefined);"# = some true := by kernel_rfl

theorem atBeyondWrong : checked r#"var x=[0,1];assert.sameValue(x.at(Infinity),1);"# = some false := by kernel_rfl

theorem atAbsent : checked r#"var x=[0,,2];assert.sameValue(x.at(1),undefined);"# = some true := by kernel_rfl

theorem atAbsentWrong : checked r#"var x=[0,,2];assert.sameValue(x.at(1),2);"# = some false := by kernel_rfl

theorem atInherited : checked r#"var x=[0,,2];Array.prototype[1]=8;assert.sameValue(x.at(1),8);"# = some true := by kernel_rfl

theorem atInheritedWrong : checked r#"var x=[0,,2];Array.prototype[1]=8;assert.sameValue(x.at(1),undefined);"# = some false := by kernel_rfl

theorem atTruncates : checked r#"var x=[0,1,2];assert.sameValue(x.at(-1.75),2);"# = some true := by kernel_rfl

theorem atTruncatesWrong : checked r#"var x=[0,1,2];assert.sameValue(x.at(-1.75),1);"# = some false := by kernel_rfl

theorem atPrototype : checked r#"var obj={length:2,0:5,1:7};assert.sameValue([].at.call(obj,1),7);"# = some true := by kernel_rfl

theorem atPrototypeWrong : checked r#"var obj={length:2,0:5,1:7};assert.sameValue([].at.call(obj,1),5);"# = some false := by kernel_rfl

theorem atConversion : checked r#"var x=[0,1];var obj={valueOf:function(){x[1]=7;return -1;}};assert.sameValue(x.at(obj),7);"# = some true := by kernel_rfl

theorem atConversionWrong : checked r#"var x=[0,1];var obj={valueOf:function(){x[1]=7;return -1;}};assert.sameValue(x.at(obj),1);"# = some false := by kernel_rfl

theorem atArgument : checked r#"var x=[0,1];var arr=[0];Object.defineProperty(arr,'0',{get:function(){x[1]=8;return 1;}});assert.sameValue(x.at(arr[0]),8);"# = some true := by kernel_rfl

theorem atArgumentWrong : checked r#"var x=[0,1];var arr=[0];Object.defineProperty(arr,'0',{get:function(){x[1]=8;return 1;}});assert.sameValue(x.at(arr[0]),1);"# = some false := by kernel_rfl

theorem copyForward : checked r#"var x=[0,1,2,3];x.copyWithin(0,1);assert.sameValue(x[1],2);"# = some true := by kernel_rfl

theorem copyForwardWrong : checked r#"var x=[0,1,2,3];x.copyWithin(0,1);assert.sameValue(x[1],3);"# = some false := by kernel_rfl

theorem copyBackward : checked r#"var x=[0,1,2,3];x.copyWithin(1,0);assert.sameValue(x[3],2);"# = some true := by kernel_rfl

theorem copyBackwardWrong : checked r#"var x=[0,1,2,3];x.copyWithin(1,0);assert.sameValue(x[3],0);"# = some false := by kernel_rfl

theorem copyIdentity : checked r#"var x=[0,1,2];assert.sameValue(x.copyWithin(-1),x);"# = some true := by kernel_rfl

theorem copyIdentityWrong : checked r#"var x=[0,1,2];assert.sameValue(x.copyWithin(-1),undefined);"# = some false := by kernel_rfl

theorem copyHole : checked r#"var x=[0,,2];x.copyWithin(0,1,2);assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem copyHoleWrong : checked r#"var x=[0,,2];x.copyWithin(0,1,2);assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem copyInherited : checked r#"var x=[0,,2];Array.prototype[1]=8;x.copyWithin(0,1,2);assert.sameValue(x[0],8);"# = some true := by kernel_rfl

theorem copyInheritedWrong : checked r#"var x=[0,,2];Array.prototype[1]=8;x.copyWithin(0,1,2);assert.sameValue(x[0],undefined);"# = some false := by kernel_rfl

theorem copyReadThrows : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.copyWithin(0,1);});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem copyReadThrowsWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.copyWithin(0,1);});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem copyDeleteThrows : checked r#"var x=[0,1,2,,];Object.defineProperty(x,'1',{value:1,configurable:false});assert.throws(TypeError,function(){x.copyWithin(0,2);});assert.sameValue(x[0],2);"# = some true := by kernel_rfl

theorem copyDeleteThrowsWrong : checked r#"var x=[0,1,2,,];Object.defineProperty(x,'1',{value:1,configurable:false});assert.throws(TypeError,function(){x.copyWithin(0,2);});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem fillHoles : checked r#"var x=[0,,2];x.fill(undefined,1,2);assert.sameValue(x.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem fillHolesWrong : checked r#"var x=[0,,2];x.fill(undefined,1,2);assert.sameValue(x.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem fillEnd : checked r#"var x=[0,1,2];x.fill(8,-2,-1);assert.sameValue(x[2],2);"# = some true := by kernel_rfl

theorem fillEndWrong : checked r#"var x=[0,1,2];x.fill(8,-2,-1);assert.sameValue(x[2],8);"# = some false := by kernel_rfl

theorem fillReturns : checked r#"var x=[];assert.sameValue(x.fill(8),x);"# = some true := by kernel_rfl

theorem fillReturnsWrong : checked r#"var x=[];assert.sameValue(x.fill(8),undefined);"# = some false := by kernel_rfl

theorem fillReadonly : checked r#"var x=[0,,2];Object.defineProperty(x,'1',{value:1});assert.throws(TypeError,function(){x.fill(7);});assert.sameValue(x[0],7);"# = some true := by kernel_rfl

theorem fillReadonlyWrong : checked r#"var x=[0,,2];Object.defineProperty(x,'1',{value:1});assert.throws(TypeError,function(){x.fill(7);});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem fillGeneric : checked r#"var obj={length:2};var arr=[].fill.call(obj,4);assert.sameValue(arr,obj);assert.sameValue(obj[1],4);"# = some true := by kernel_rfl

theorem fillGenericWrong : checked r#"var obj={length:2};var arr=[].fill.call(obj,4);assert.sameValue(arr,obj);assert.sameValue(obj[1],undefined);"# = some false := by kernel_rfl

theorem reverseRightHole : checked r#"var x=[0,1,,];x.reverse();assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem reverseRightHoleWrong : checked r#"var x=[0,1,,];x.reverse();assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem reverseLeftHole : checked r#"var x=[,1,2];x.reverse();assert.sameValue(x.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem reverseLeftHoleWrong : checked r#"var x=[,1,2];x.reverse();assert.sameValue(x.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem reverseHoles : checked r#"var x=[,,];x.reverse();assert.sameValue(x.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem reverseHolesWrong : checked r#"var x=[,,];x.reverse();assert.sameValue(x.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem reverseReturns : checked r#"var x=[0,1,2];assert.sameValue(x.reverse(),x);"# = some true := by kernel_rfl

theorem reverseReturnsWrong : checked r#"var x=[0,1,2];assert.sameValue(x.reverse(),undefined);"# = some false := by kernel_rfl

theorem reverseHalf : checked r#"var x=[0,1,2,3];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.reverse();});assert.sameValue(x[0],3);"# = some true := by kernel_rfl

theorem reverseHalfWrong : checked r#"var x=[0,1,2,3];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.reverse();});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem reverseDelete : checked r#"var x=[,1,2];Object.defineProperty(x,'2',{value:2,configurable:false});assert.throws(TypeError,function(){x.reverse();});assert.sameValue(x[0],2);"# = some true := by kernel_rfl

theorem reverseDeleteWrong : checked r#"var x=[,1,2];Object.defineProperty(x,'2',{value:2,configurable:false});assert.throws(TypeError,function(){x.reverse();});assert.sameValue(x[0],undefined);"# = some false := by kernel_rfl

theorem reverseFrozen : checked r#"var x=Object.freeze([1,2]);assert.throws(TypeError,function(){x.reverse();});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem reverseFrozenWrong : checked r#"var x=Object.freeze([1,2]);assert.throws(TypeError,function(){x.reverse();});assert.sameValue(x[0],2);"# = some false := by kernel_rfl

end JsProof.Test262.RangeScripts.Controls

#print axioms JsProof.Test262.RangeScripts.Controls.atNegative
#print axioms JsProof.Test262.RangeScripts.Controls.atNegativeWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atBeyond
#print axioms JsProof.Test262.RangeScripts.Controls.atBeyondWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atAbsent
#print axioms JsProof.Test262.RangeScripts.Controls.atAbsentWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atInherited
#print axioms JsProof.Test262.RangeScripts.Controls.atInheritedWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atTruncates
#print axioms JsProof.Test262.RangeScripts.Controls.atTruncatesWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atPrototype
#print axioms JsProof.Test262.RangeScripts.Controls.atPrototypeWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atConversion
#print axioms JsProof.Test262.RangeScripts.Controls.atConversionWrong
#print axioms JsProof.Test262.RangeScripts.Controls.atArgument
#print axioms JsProof.Test262.RangeScripts.Controls.atArgumentWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyForward
#print axioms JsProof.Test262.RangeScripts.Controls.copyForwardWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyBackward
#print axioms JsProof.Test262.RangeScripts.Controls.copyBackwardWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyIdentity
#print axioms JsProof.Test262.RangeScripts.Controls.copyIdentityWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyHole
#print axioms JsProof.Test262.RangeScripts.Controls.copyHoleWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyInherited
#print axioms JsProof.Test262.RangeScripts.Controls.copyInheritedWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyReadThrows
#print axioms JsProof.Test262.RangeScripts.Controls.copyReadThrowsWrong
#print axioms JsProof.Test262.RangeScripts.Controls.copyDeleteThrows
#print axioms JsProof.Test262.RangeScripts.Controls.copyDeleteThrowsWrong
#print axioms JsProof.Test262.RangeScripts.Controls.fillHoles
#print axioms JsProof.Test262.RangeScripts.Controls.fillHolesWrong
#print axioms JsProof.Test262.RangeScripts.Controls.fillEnd
#print axioms JsProof.Test262.RangeScripts.Controls.fillEndWrong
#print axioms JsProof.Test262.RangeScripts.Controls.fillReturns
#print axioms JsProof.Test262.RangeScripts.Controls.fillReturnsWrong
#print axioms JsProof.Test262.RangeScripts.Controls.fillReadonly
#print axioms JsProof.Test262.RangeScripts.Controls.fillReadonlyWrong
#print axioms JsProof.Test262.RangeScripts.Controls.fillGeneric
#print axioms JsProof.Test262.RangeScripts.Controls.fillGenericWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseRightHole
#print axioms JsProof.Test262.RangeScripts.Controls.reverseRightHoleWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseLeftHole
#print axioms JsProof.Test262.RangeScripts.Controls.reverseLeftHoleWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseHoles
#print axioms JsProof.Test262.RangeScripts.Controls.reverseHolesWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseReturns
#print axioms JsProof.Test262.RangeScripts.Controls.reverseReturnsWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseHalf
#print axioms JsProof.Test262.RangeScripts.Controls.reverseHalfWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseDelete
#print axioms JsProof.Test262.RangeScripts.Controls.reverseDeleteWrong
#print axioms JsProof.Test262.RangeScripts.Controls.reverseFrozen
#print axioms JsProof.Test262.RangeScripts.Controls.reverseFrozenWrong

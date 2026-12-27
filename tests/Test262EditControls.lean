import Test262Edit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EditScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sliceNegative : checked r#"var arr=[0,1,2,3].slice(-3,-1);assert.sameValue(arr.length,2);assert.sameValue(arr[0],1);"# = some true := by kernel_rfl

theorem sliceNegativeWrong : checked r#"var arr=[0,1,2,3].slice(-3,-1);assert.sameValue(arr.length,2);assert.sameValue(arr[0],2);"# = some false := by kernel_rfl

theorem sliceMissing : checked r#"var arr=[1,,3].slice(0,undefined);assert.sameValue(arr.length,3);assert.sameValue(arr.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem sliceMissingWrong : checked r#"var arr=[1,,3].slice(0,undefined);assert.sameValue(arr.length,3);assert.sameValue(arr.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem sliceValue : checked r#"var arr=[1,undefined,3].slice(0);assert.sameValue(arr.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem sliceValueWrong : checked r#"var arr=[1,undefined,3].slice(0);assert.sameValue(arr.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem sliceInherited : checked r#"Array.prototype[1]=7;var x=[1,,2];var arr=x.slice(1);assert.sameValue(arr[0],7);assert.sameValue(arr.hasOwnProperty(0),true);"# = some true := by kernel_rfl

theorem sliceInheritedWrong : checked r#"Array.prototype[1]=7;var x=[1,,2];var arr=x.slice(1);assert.sameValue(arr[0],7);assert.sameValue(arr.hasOwnProperty(0),false);"# = some false := by kernel_rfl

theorem deleteReveals : checked r#"Array.prototype[0]=7;var x=[1];var arr=x.slice();delete arr[0];assert.sameValue(arr[0],7);assert.sameValue(arr.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem deleteRevealsWrong : checked r#"Array.prototype[0]=7;var x=[1];var arr=x.slice();delete arr[0];assert.sameValue(arr[0],7);assert.sameValue(arr.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem sliceDefaultSpecies : checked r#"var obj={0:1,length:1};obj.slice=Array.prototype.slice;var arr=obj.slice();assert.sameValue(Array.isArray(arr),true);"# = some true := by kernel_rfl

theorem sliceDefaultSpeciesWrong : checked r#"var obj={0:1,length:1};obj.slice=Array.prototype.slice;var arr=obj.slice();assert.sameValue(Array.isArray(arr),false);"# = some false := by kernel_rfl

theorem slicePrototype : checked r#"var x=[7];Object.defineProperty(Array.prototype,'0',{value:9,writable:false,configurable:true});var arr=x.slice();assert.sameValue(arr.hasOwnProperty(0),true);assert.sameValue(arr[0],7);"# = some true := by kernel_rfl

theorem slicePrototypeWrong : checked r#"var x=[7];Object.defineProperty(Array.prototype,'0',{value:9,writable:false,configurable:true});var arr=x.slice();assert.sameValue(arr.hasOwnProperty(0),true);assert.sameValue(arr[0],9);"# = some false := by kernel_rfl

theorem spliceNone : checked r#"var x=[0,1,2];var arr=x.splice();assert.sameValue(arr.length,0);assert.sameValue(x.length,3);"# = some true := by kernel_rfl

theorem spliceNoneWrong : checked r#"var x=[0,1,2];var arr=x.splice();assert.sameValue(arr.length,0);assert.sameValue(x.length,0);"# = some false := by kernel_rfl

theorem spliceMissing : checked r#"var x=[0,1,2];var arr=x.splice(1);assert.sameValue(arr.length,2);assert.sameValue(x.length,1);"# = some true := by kernel_rfl

theorem spliceMissingWrong : checked r#"var x=[0,1,2];var arr=x.splice(1);assert.sameValue(arr.length,2);assert.sameValue(x.length,3);"# = some false := by kernel_rfl

theorem spliceUndefined : checked r#"var x=[0,1,2];var arr=x.splice(1,undefined);assert.sameValue(arr.length,0);assert.sameValue(x.length,3);"# = some true := by kernel_rfl

theorem spliceUndefinedWrong : checked r#"var x=[0,1,2];var arr=x.splice(1,undefined);assert.sameValue(arr.length,0);assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem spliceBackward : checked r#"var x=[0,1,2,3];var arr=x.splice(0,1,7,8);assert.sameValue(x[2],1);assert.sameValue(arr[0],0);assert.sameValue(x[4],3);"# = some true := by kernel_rfl

theorem spliceBackwardWrong : checked r#"var x=[0,1,2,3];var arr=x.splice(0,1,7,8);assert.sameValue(x[2],1);assert.sameValue(arr[0],0);assert.sameValue(x[4],1);"# = some false := by kernel_rfl

theorem spliceForward : checked r#"var x=[0,1,2,3,4];x.splice(0,2,7);assert.sameValue(x[0],7);assert.sameValue(x[1],2);"# = some true := by kernel_rfl

theorem spliceForwardWrong : checked r#"var x=[0,1,2,3,4];x.splice(0,2,7);assert.sameValue(x[0],7);assert.sameValue(x[1],4);"# = some false := by kernel_rfl

theorem spliceHoles : checked r#"var x=[1,,3];x.splice(0,1);assert.sameValue(x[1],3);assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem spliceHolesWrong : checked r#"var x=[1,,3];x.splice(0,1);assert.sameValue(x[1],3);assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem spliceOverZero : checked r#"var x=[1,2];var arr=x.splice(-Infinity,Infinity,9);assert.sameValue(x[0],9);assert.sameValue(arr.length,2);"# = some true := by kernel_rfl

theorem spliceOverZeroWrong : checked r#"var x=[1,2];var arr=x.splice(-Infinity,Infinity,9);assert.sameValue(x[0],9);assert.sameValue(arr.length,0);"# = some false := by kernel_rfl

theorem spliceConverts : checked r#"var x=[1,2,3];var obj={valueOf:function(){x[0]=9;return 0;}};var arr=x.splice(obj,1);assert.sameValue(arr[0],9);"# = some true := by kernel_rfl

theorem spliceConvertsWrong : checked r#"var x=[1,2,3];var obj={valueOf:function(){x[0]=9;return 0;}};var arr=x.splice(obj,1);assert.sameValue(arr[0],1);"# = some false := by kernel_rfl

theorem spliceOrdered : checked r#"var x=[1,2,3];var a={valueOf:function(){x[0]=9;return 0;}};var b={valueOf:function(){x[0]=8;return 1;}};var arr=x.splice(a,b);assert.sameValue(arr[0],8);"# = some true := by kernel_rfl

theorem spliceOrderedWrong : checked r#"var x=[1,2,3];var a={valueOf:function(){x[0]=9;return 0;}};var b={valueOf:function(){x[0]=8;return 1;}};var arr=x.splice(a,b);assert.sameValue(arr[0],9);"# = some false := by kernel_rfl

theorem sliceCaptured : checked r#"var x=[1,2,3];var a={valueOf:function(){x.length=1;return 0;}};var arr=x.slice(a);assert.sameValue(arr[1],undefined);assert.sameValue(arr.length,3);"# = some true := by kernel_rfl

theorem sliceCapturedWrong : checked r#"var x=[1,2,3];var a={valueOf:function(){x.length=1;return 0;}};var arr=x.slice(a);assert.sameValue(arr[1],undefined);assert.sameValue(arr.length,1);"# = some false := by kernel_rfl

theorem splicePartialWrite : checked r#"var x=[0,,2,3];Object.defineProperty(x,'1',{value:1});assert.throws(TypeError,function(){x.splice(0,1);});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem splicePartialWriteWrong : checked r#"var x=[0,,2,3];Object.defineProperty(x,'1',{value:1});assert.throws(TypeError,function(){x.splice(0,1);});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem splicePartialDelete : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{value:1,configurable:false});assert.throws(TypeError,function(){x.splice(1,2);});assert.sameValue(x.length,3);assert.sameValue(x.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem splicePartialDeleteWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{value:1,configurable:false});assert.throws(TypeError,function(){x.splice(1,2);});assert.sameValue(x.length,3);assert.sameValue(x.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem splicePartialResize : checked r#"var x=[0,1,2];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.splice(1,1,7);});assert.sameValue(x[1],7);"# = some true := by kernel_rfl

theorem splicePartialResizeWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.splice(1,1,7);});assert.sameValue(x[1],1);"# = some false := by kernel_rfl

theorem splicePartialRead : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.splice(0,1);});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem splicePartialReadWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.splice(0,1);});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem spliceThrowPrior : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.splice(0,2);});assert.sameValue(x[0],0);"# = some true := by kernel_rfl

theorem spliceThrowPriorWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.splice(0,2);});assert.sameValue(x[0],2);"# = some false := by kernel_rfl

theorem spliceInherited : checked r#"Object.prototype[0]=4;Object.prototype.length=1;Object.prototype.splice=Array.prototype.splice;var obj={};var arr=obj.splice(0,1);assert.sameValue(obj.length,0);assert.sameValue(arr[0],4);"# = some true := by kernel_rfl

theorem spliceInheritedWrong : checked r#"Object.prototype[0]=4;Object.prototype.length=1;Object.prototype.splice=Array.prototype.splice;var obj={};var arr=obj.splice(0,1);assert.sameValue(obj.length,0);assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem sliceSignedZero : checked r#"var arr=[-0].slice();assert.sameValue(arr[0],-0);"# = some true := by kernel_rfl

theorem sliceSignedZeroWrong : checked r#"var arr=[-0].slice();assert.sameValue(arr[0],0);"# = some false := by kernel_rfl

theorem sliceNaN : checked r#"var arr=[NaN].slice();assert.sameValue(arr[0],NaN);"# = some true := by kernel_rfl

theorem sliceNaNWrong : checked r#"var arr=[NaN].slice();assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem sliceRange : checked r#"var o={length:4294967296};assert.throws(RangeError,function(){Array.prototype.slice.call(o);});"# = some true := by kernel_rfl

theorem sliceRangeWrong : checked r#"var o={length:4294967296};assert.throws(TypeError,function(){Array.prototype.slice.call(o);});"# = some false := by kernel_rfl

theorem spliceType : checked r#"var o={length:9007199254740991};assert.throws(TypeError,function(){Array.prototype.splice.call(o,0,0,1);});"# = some true := by kernel_rfl

theorem spliceTypeWrong : checked r#"var o={length:9007199254740991};assert.throws(RangeError,function(){Array.prototype.splice.call(o,0,0,1);});"# = some false := by kernel_rfl

theorem spliceNull : checked r#"assert.throws(TypeError,function(){Array.prototype.splice.call(null,0,0);});"# = some true := by kernel_rfl

theorem spliceNullWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.splice.call(null,0,0);});"# = some false := by kernel_rfl

theorem spliceInvalid : checked r#"var x=[0];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.splice();});"# = some true := by kernel_rfl

theorem spliceInvalidWrong : checked r#"var x=[0];Object.defineProperty(x,'length',{writable:false});assert.throws(RangeError,function(){x.splice();});"# = some false := by kernel_rfl

theorem legacyZero : checked r#"var arr=[-0].slice();if(arr[0]!==0){throw new Test262Error("not zero "+(arr[0]));}"# = some true := by kernel_rfl

theorem legacyNaN : checked r#"var arr=[NaN].slice();if(arr[0]!==NaN){throw new Test262Error("not NaN "+(arr[0]));}"# = some false := by kernel_rfl

end JsProof.Test262.EditScripts.Controls

#print axioms JsProof.Test262.EditScripts.Controls.sliceNegative
#print axioms JsProof.Test262.EditScripts.Controls.sliceNegativeWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceMissing
#print axioms JsProof.Test262.EditScripts.Controls.sliceMissingWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceValue
#print axioms JsProof.Test262.EditScripts.Controls.sliceValueWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceInherited
#print axioms JsProof.Test262.EditScripts.Controls.sliceInheritedWrong
#print axioms JsProof.Test262.EditScripts.Controls.deleteReveals
#print axioms JsProof.Test262.EditScripts.Controls.deleteRevealsWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceDefaultSpecies
#print axioms JsProof.Test262.EditScripts.Controls.sliceDefaultSpeciesWrong
#print axioms JsProof.Test262.EditScripts.Controls.slicePrototype
#print axioms JsProof.Test262.EditScripts.Controls.slicePrototypeWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceNone
#print axioms JsProof.Test262.EditScripts.Controls.spliceNoneWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceMissing
#print axioms JsProof.Test262.EditScripts.Controls.spliceMissingWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceUndefined
#print axioms JsProof.Test262.EditScripts.Controls.spliceUndefinedWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceBackward
#print axioms JsProof.Test262.EditScripts.Controls.spliceBackwardWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceForward
#print axioms JsProof.Test262.EditScripts.Controls.spliceForwardWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceHoles
#print axioms JsProof.Test262.EditScripts.Controls.spliceHolesWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceOverZero
#print axioms JsProof.Test262.EditScripts.Controls.spliceOverZeroWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceConverts
#print axioms JsProof.Test262.EditScripts.Controls.spliceConvertsWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceOrdered
#print axioms JsProof.Test262.EditScripts.Controls.spliceOrderedWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceCaptured
#print axioms JsProof.Test262.EditScripts.Controls.sliceCapturedWrong
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialWrite
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialWriteWrong
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialDelete
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialDeleteWrong
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialResize
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialResizeWrong
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialRead
#print axioms JsProof.Test262.EditScripts.Controls.splicePartialReadWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceThrowPrior
#print axioms JsProof.Test262.EditScripts.Controls.spliceThrowPriorWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceInherited
#print axioms JsProof.Test262.EditScripts.Controls.spliceInheritedWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceSignedZero
#print axioms JsProof.Test262.EditScripts.Controls.sliceSignedZeroWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceNaN
#print axioms JsProof.Test262.EditScripts.Controls.sliceNaNWrong
#print axioms JsProof.Test262.EditScripts.Controls.sliceRange
#print axioms JsProof.Test262.EditScripts.Controls.sliceRangeWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceType
#print axioms JsProof.Test262.EditScripts.Controls.spliceTypeWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceNull
#print axioms JsProof.Test262.EditScripts.Controls.spliceNullWrong
#print axioms JsProof.Test262.EditScripts.Controls.spliceInvalid
#print axioms JsProof.Test262.EditScripts.Controls.spliceInvalidWrong
#print axioms JsProof.Test262.EditScripts.Controls.legacyZero
#print axioms JsProof.Test262.EditScripts.Controls.legacyNaN

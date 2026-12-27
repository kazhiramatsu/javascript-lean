import Test262Concat
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ConcatScripts.CopyControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check (ss.any usesComparison) ss)
    | none => none
  | .error _ => none

theorem earlyArgument : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=6;return 3;}});var arr=[].concat(x,y[0]);assert.sameValue(arr[1],1);"# = some true := by kernel_rfl

theorem earlyArgumentWrong : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=6;return 3;}});var arr=[].concat(x,y[0]);assert.sameValue(arr[1],6);"# = some false := by kernel_rfl

theorem indexChange : checked r#"var x=[0,1];Object.defineProperty(x,'0',{get(){delete x[1];return 0;}});var arr=[].concat(x);assert.sameValue(arr.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem indexChangeWrong : checked r#"var x=[0,1];Object.defineProperty(x,'0',{get(){delete x[1];return 0;}});var arr=[].concat(x);assert.sameValue(arr.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem callWrapper : checked r#"assert.sameValue(Array.prototype.concat.call(false)[0] instanceof Boolean,true);"# = some true := by kernel_rfl

theorem callWrapperWrong : checked r#"assert.sameValue(Array.prototype.concat.call(false)[0] instanceof Boolean,false);"# = some false := by kernel_rfl

theorem unboxedString : checked r#"String.prototype[Symbol.isConcatSpreadable]=true;var arr=[].concat('abc');assert.sameValue(arr.length,1);"# = some true := by kernel_rfl

theorem unboxedStringWrong : checked r#"String.prototype[Symbol.isConcatSpreadable]=true;var arr=[].concat('abc');assert.sameValue(arr.length,3);"# = some false := by kernel_rfl

theorem boxedString : checked r#"var x=new String('abc');x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr[1],'b');"# = some true := by kernel_rfl

theorem boxedStringWrong : checked r#"var x=new String('abc');x[Symbol.isConcatSpreadable]=true;var arr=[].concat(x);assert.sameValue(arr[1],'a');"# = some false := by kernel_rfl

theorem borrow : checked r#"var obj={0:5,length:1};obj.concat=Array.prototype.concat;var arr=obj.concat(7);assert.sameValue(arr[0],obj);"# = some true := by kernel_rfl

theorem borrowWrong : checked r#"var obj={0:5,length:1};obj.concat=Array.prototype.concat;var arr=obj.concat(7);assert.sameValue(arr[0],5);"# = some false := by kernel_rfl

theorem nullSpecies : checked r#"var x=[1];x.constructor={};x.constructor[Symbol.species]=null;var arr=x.concat();assert.sameValue(Array.isArray(arr),true);"# = some true := by kernel_rfl

theorem nullSpeciesWrong : checked r#"var x=[1];x.constructor={};x.constructor[Symbol.species]=null;var arr=x.concat();assert.sameValue(Array.isArray(arr),false);"# = some false := by kernel_rfl

theorem undefinedSpecies : checked r#"var x=[1];x.constructor={};x.constructor[Symbol.species]=undefined;var arr=x.concat();assert.sameValue(Object.getPrototypeOf(arr),Array.prototype);"# = some true := by kernel_rfl

theorem undefinedSpeciesWrong : checked r#"var x=[1];x.constructor={};x.constructor[Symbol.species]=undefined;var arr=x.concat();assert.sameValue(Object.getPrototypeOf(arr),Object.prototype);"# = some false := by kernel_rfl

theorem undefinedCtor : checked r#"var x=[1];x.constructor=undefined;var arr=x.concat();assert.sameValue(arr[0],1);"# = some true := by kernel_rfl

theorem undefinedCtorWrong : checked r#"var x=[1];x.constructor=undefined;var arr=x.concat();assert.sameValue(arr[0],undefined);"# = some false := by kernel_rfl

theorem constructorBeforeSpread : checked r#"var x=[0];var y=[0];Object.defineProperty(x,'constructor',{get(){y[0]=1;return undefined;}});Object.defineProperty(x,Symbol.isConcatSpreadable,{get(){y[0]=2;return true;}});var arr=x.concat();assert.sameValue(y[0],2);"# = some true := by kernel_rfl

theorem constructorBeforeSpreadWrong : checked r#"var x=[0];var y=[0];Object.defineProperty(x,'constructor',{get(){y[0]=1;return undefined;}});Object.defineProperty(x,Symbol.isConcatSpreadable,{get(){y[0]=2;return true;}});var arr=x.concat();assert.sameValue(y[0],1);"# = some false := by kernel_rfl

theorem speciesBeforeElement : checked r#"var x=[0];x.constructor={};Object.defineProperty(x.constructor,Symbol.species,{get(){x[0]=7;return null;}});var arr=x.concat();assert.sameValue(arr[0],7);"# = some true := by kernel_rfl

theorem speciesBeforeElementWrong : checked r#"var x=[0];x.constructor={};Object.defineProperty(x.constructor,Symbol.species,{get(){x[0]=7;return null;}});var arr=x.concat();assert.sameValue(arr[0],0);"# = some false := by kernel_rfl

theorem argumentCtorIgnored : checked r#"var x=[0];Object.defineProperty(x,'constructor',{get(){throw new TypeError();}});var arr=[].concat(x);assert.sameValue(arr[0],0);"# = some true := by kernel_rfl

theorem argumentCtorIgnoredWrong : checked r#"var x=[0];Object.defineProperty(x,'constructor',{get(){throw new TypeError();}});var arr=[].concat(x);assert.sameValue(arr[0],1);"# = some false := by kernel_rfl

theorem nonArrayCtorIgnored : checked r#"var obj={0:1,length:1};Object.defineProperty(obj,'constructor',{get(){throw new TypeError();}});var arr=[].concat.call(obj);assert.sameValue(arr[0],obj);"# = some true := by kernel_rfl

theorem nonArrayCtorIgnoredWrong : checked r#"var obj={0:1,length:1};Object.defineProperty(obj,'constructor',{get(){throw new TypeError();}});var arr=[].concat.call(obj);assert.sameValue(arr[0],1);"# = some false := by kernel_rfl

theorem failureEffect : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=7;throw new RangeError();}});assert.throws(RangeError,function(){[].concat(x,y);});assert.sameValue(y[0],7);"# = some true := by kernel_rfl

theorem failureEffectWrong : checked r#"var x=[0];var y=[1];Object.defineProperty(x,'0',{get(){y[0]=7;throw new RangeError();}});assert.throws(RangeError,function(){[].concat(x,y);});assert.sameValue(y[0],1);"# = some false := by kernel_rfl

theorem stopsAtFirst : checked r#"var x=[0];var y=[1];var a=[0];Object.defineProperty(x,'0',{get(){throw new RangeError();}});Object.defineProperty(y,Symbol.isConcatSpreadable,{get(){a[0]=7;return true;}});assert.throws(RangeError,function(){[].concat(x,y);});assert.sameValue(a[0],0);"# = some true := by kernel_rfl

theorem stopsAtFirstWrong : checked r#"var x=[0];var y=[1];var a=[0];Object.defineProperty(x,'0',{get(){throw new RangeError();}});Object.defineProperty(y,Symbol.isConcatSpreadable,{get(){a[0]=7;return true;}});assert.throws(RangeError,function(){[].concat(x,y);});assert.sameValue(a[0],7);"# = some false := by kernel_rfl

theorem lengthBeforeIndex : checked r#"var x={length:Number.MAX_SAFE_INTEGER};var y=[0];x[Symbol.isConcatSpreadable]=true;Object.defineProperty(x,'0',{get(){y[0]=1;return 2;}});assert.throws(TypeError,function(){[0].concat(x);});assert.sameValue(y[0],0);"# = some true := by kernel_rfl

theorem lengthBeforeIndexWrong : checked r#"var x={length:Number.MAX_SAFE_INTEGER};var y=[0];x[Symbol.isConcatSpreadable]=true;Object.defineProperty(x,'0',{get(){y[0]=1;return 2;}});assert.throws(TypeError,function(){[0].concat(x);});assert.sameValue(y[0],1);"# = some false := by kernel_rfl

theorem hugeLater : checked r#"var y=[0];var x={length:5000,get 0(){y[0]=1;return 1;},get 2(){y[0]=2;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[0,1].concat(x);});assert.sameValue(y[0],2);"# = some true := by kernel_rfl

theorem hugeLaterWrong : checked r#"var y=[0];var x={length:5000,get 0(){y[0]=1;return 1;},get 2(){y[0]=2;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[0,1].concat(x);});assert.sameValue(y[0],1);"# = some false := by kernel_rfl

theorem nullConstructor : checked r#"var x=[];x.constructor=null;assert.throws(TypeError,function(){x.concat();});"# = some true := by kernel_rfl

theorem wrongNullConstructor : checked r#"var x=[];x.constructor=null;assert.throws(RangeError,function(){x.concat();});"# = some false := by kernel_rfl

theorem throwingSpecies : checked r#"var Ctor=function(){throw new Test262Error();};var x=[];x.constructor={};x.constructor[Symbol.species]=Ctor;assert.throws(Test262Error,function(){x.concat();});"# = some true := by kernel_rfl

theorem wrongThrowingSpecies : checked r#"var Ctor=function(){throw new Test262Error();};var x=[];x.constructor={};x.constructor[Symbol.species]=Ctor;assert.throws(RangeError,function(){x.concat();});"# = some false := by kernel_rfl

theorem nonConstructorSpecies : checked r#"var x=[];x.constructor={};x.constructor[Symbol.species]={};assert.throws(TypeError,function(){x.concat();});"# = some true := by kernel_rfl

theorem wrongNonConstructor : checked r#"var x=[];x.constructor={};x.constructor[Symbol.species]={};assert.throws(Test262Error,function(){x.concat();});"# = some false := by kernel_rfl

theorem nullMethods : checked r#"var obj={length:{toString:null,valueOf:null}};obj[Symbol.isConcatSpreadable]=true;assert.throws(TypeError,function(){[].concat(obj);});"# = some true := by kernel_rfl

theorem wrongNullMethods : checked r#"var obj={length:{toString:null,valueOf:null}};obj[Symbol.isConcatSpreadable]=true;assert.throws(Test262Error,function(){[].concat(obj);});"# = some false := by kernel_rfl

theorem sameNumber : checked r#"assert.compareArray([NaN].concat([-0]),[NaN,-0]);"# = some true := by kernel_rfl

theorem signedZero : checked r#"assert.compareArray([NaN].concat([-0]),[NaN,0]);"# = some false := by kernel_rfl

theorem sameHole : checked r#"assert.compareArray([0].concat([,2]),[0,undefined,2]);"# = some true := by kernel_rfl

theorem holeNull : checked r#"assert.compareArray([0].concat([,2]),[0,null,2]);"# = some false := by kernel_rfl

theorem sameText : checked r#"var x=new String('\uD83D\uDE00');x[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(x),['\uD83D','\uDE00']);"# = some true := by kernel_rfl

theorem wrongText : checked r#"var x=new String('\uD83D\uDE00');x[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(x),['\uD83D\uDE00']);"# = some false := by kernel_rfl

theorem nullReceiver : checked r#"assert.throws(TypeError,function(){[].concat.call(null);});"# = some true := by kernel_rfl

theorem wrongReceiver : checked r#"assert.throws(RangeError,function(){[].concat.call(null);});"# = some false := by kernel_rfl

end JsProof.Test262.ConcatScripts.CopyControls

#print axioms JsProof.Test262.ConcatScripts.CopyControls.earlyArgument
#print axioms JsProof.Test262.ConcatScripts.CopyControls.earlyArgumentWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.indexChange
#print axioms JsProof.Test262.ConcatScripts.CopyControls.indexChangeWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.callWrapper
#print axioms JsProof.Test262.ConcatScripts.CopyControls.callWrapperWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.unboxedString
#print axioms JsProof.Test262.ConcatScripts.CopyControls.unboxedStringWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.boxedString
#print axioms JsProof.Test262.ConcatScripts.CopyControls.boxedStringWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.borrow
#print axioms JsProof.Test262.ConcatScripts.CopyControls.borrowWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nullSpecies
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nullSpeciesWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.undefinedSpecies
#print axioms JsProof.Test262.ConcatScripts.CopyControls.undefinedSpeciesWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.undefinedCtor
#print axioms JsProof.Test262.ConcatScripts.CopyControls.undefinedCtorWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.constructorBeforeSpread
#print axioms JsProof.Test262.ConcatScripts.CopyControls.constructorBeforeSpreadWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.speciesBeforeElement
#print axioms JsProof.Test262.ConcatScripts.CopyControls.speciesBeforeElementWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.argumentCtorIgnored
#print axioms JsProof.Test262.ConcatScripts.CopyControls.argumentCtorIgnoredWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nonArrayCtorIgnored
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nonArrayCtorIgnoredWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.failureEffect
#print axioms JsProof.Test262.ConcatScripts.CopyControls.failureEffectWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.stopsAtFirst
#print axioms JsProof.Test262.ConcatScripts.CopyControls.stopsAtFirstWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.lengthBeforeIndex
#print axioms JsProof.Test262.ConcatScripts.CopyControls.lengthBeforeIndexWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.hugeLater
#print axioms JsProof.Test262.ConcatScripts.CopyControls.hugeLaterWrong
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nullConstructor
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongNullConstructor
#print axioms JsProof.Test262.ConcatScripts.CopyControls.throwingSpecies
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongThrowingSpecies
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nonConstructorSpecies
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongNonConstructor
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nullMethods
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongNullMethods
#print axioms JsProof.Test262.ConcatScripts.CopyControls.sameNumber
#print axioms JsProof.Test262.ConcatScripts.CopyControls.signedZero
#print axioms JsProof.Test262.ConcatScripts.CopyControls.sameHole
#print axioms JsProof.Test262.ConcatScripts.CopyControls.holeNull
#print axioms JsProof.Test262.ConcatScripts.CopyControls.sameText
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongText
#print axioms JsProof.Test262.ConcatScripts.CopyControls.nullReceiver
#print axioms JsProof.Test262.ConcatScripts.CopyControls.wrongReceiver

import Test262SearchEffects
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SearchEffects.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem inheritedReceiver : checked r#"var a=[,];Object.defineProperty(Array.prototype,"0",{get:function(){return this;},configurable:true});assert.sameValue(a.indexOf(a),0);"# = some true := by kernel_rfl

theorem inheritedReceiverWrong : checked r#"var a=[,];Object.defineProperty(Array.prototype,"0",{get:function(){return this;},configurable:true});assert.sameValue(a.indexOf(a),-1);"# = some false := by kernel_rfl

theorem prototypeGetter : checked r#"var proto={};Object.defineProperty(proto,"0",{get:function(){return this;}});var Con=function(){};Con.prototype=proto;var child=new Con();child.length=1;assert.sameValue([].lastIndexOf.call(child,child),0);"# = some true := by kernel_rfl

theorem prototypeGetterWrong : checked r#"var proto={};Object.defineProperty(proto,"0",{get:function(){return this;}});var Con=function(){};Con.prototype=proto;var child=new Con();child.length=1;assert.sameValue([].lastIndexOf.call(child,child),-1);"# = some false := by kernel_rfl

theorem setterOnly : checked r#"var a=[,];Object.defineProperty(a,"0",{set:function(){}});assert.sameValue(a.indexOf(undefined),0);"# = some true := by kernel_rfl

theorem setterOnlyWrong : checked r#"var a=[,];Object.defineProperty(a,"0",{set:function(){}});assert.sameValue(a.indexOf(undefined),-1);"# = some false := by kernel_rfl

theorem ownSetterShadows : checked r#"var a=[,];Array.prototype[0]=7;Object.defineProperty(a,"0",{set:function(){}});assert.sameValue(a.indexOf(7),-1);"# = some true := by kernel_rfl

theorem ownSetterShadowsWrong : checked r#"var a=[,];Array.prototype[0]=7;Object.defineProperty(a,"0",{set:function(){}});assert.sameValue(a.indexOf(7),0);"# = some false := by kernel_rfl

theorem readOnlyDefinition : checked r#"var a=[];Object.defineProperty(a,"3",{get:function(){return 9;}});assert.sameValue(a.indexOf(9),3);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem readOnlyDefinitionWrong : checked r#"var a=[];Object.defineProperty(a,"3",{get:function(){return 9;}});assert.sameValue(a.indexOf(9),3);assert.sameValue(a.length,0);"# = some false := by kernel_rfl

theorem earlyExit : checked r#"var calls=0;var a=[7,0];Object.defineProperty(a,"1",{get:function(){calls++;return 7;}});assert.sameValue(a.indexOf(7),0);assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem earlyExitWrong : checked r#"var calls=0;var a=[7,0];Object.defineProperty(a,"1",{get:function(){calls++;return 7;}});assert.sameValue(a.indexOf(7),0);assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem getterIndices : checked r#"var a=[0,1];Object.defineProperty(a,"0",{get:function(){a[1]=4;return 0;}});assert.sameValue(a.indexOf(4),1);"# = some true := by kernel_rfl

theorem getterIndicesWrong : checked r#"var a=[0,1];Object.defineProperty(a,"0",{get:function(){a[1]=4;return 0;}});assert.sameValue(a.indexOf(4),-1);"# = some false := by kernel_rfl

theorem laterDeletion : checked r#"var a=[0,1];Object.defineProperty(a,"1",{get:function(){delete a[0];return 2;}});assert.sameValue(a.lastIndexOf(0),-1);"# = some true := by kernel_rfl

theorem laterDeletionWrong : checked r#"var a=[0,1];Object.defineProperty(a,"1",{get:function(){delete a[0];return 2;}});assert.sameValue(a.lastIndexOf(0),0);"# = some false := by kernel_rfl

theorem uncoveredPrototype : checked r#"var a=[0,1];Array.prototype[1]=7;Object.defineProperty(a,"0",{get:function(){delete a[1];return 0;}});assert.sameValue(a.indexOf(7),1);"# = some true := by kernel_rfl

theorem uncoveredPrototypeWrong : checked r#"var a=[0,1];Array.prototype[1]=7;Object.defineProperty(a,"0",{get:function(){delete a[1];return 0;}});assert.sameValue(a.indexOf(7),-1);"# = some false := by kernel_rfl

theorem freshGetter : checked r#"var a=[0,,];Object.defineProperty(a,"0",{get:function(){Object.defineProperty(a,"1",{get:function(){return 6;}});return 0;}});assert.sameValue(a.includes(6),true);"# = some true := by kernel_rfl

theorem freshGetterWrong : checked r#"var a=[0,,];Object.defineProperty(a,"0",{get:function(){Object.defineProperty(a,"1",{get:function(){return 6;}});return 0;}});assert.sameValue(a.includes(6),false);"# = some false := by kernel_rfl

theorem captureLength : checked r#"var a=[1];Object.defineProperty(a,"0",{get:function(){a[1]=2;return 1;}});assert.sameValue(a.includes(2),false);"# = some true := by kernel_rfl

theorem captureLengthWrong : checked r#"var a=[1];Object.defineProperty(a,"0",{get:function(){a[1]=2;return 1;}});assert.sameValue(a.includes(2),true);"# = some false := by kernel_rfl

theorem arrayShrink : checked r#"var a=[0,2];Object.defineProperty(a,"0",{get:function(){a.length=1;return 0;}});assert.sameValue(a.indexOf(2),-1);"# = some true := by kernel_rfl

theorem arrayShrinkWrong : checked r#"var a=[0,2];Object.defineProperty(a,"0",{get:function(){a.length=1;return 0;}});assert.sameValue(a.indexOf(2),1);"# = some false := by kernel_rfl

theorem offsetAfterLength : checked r#"var a=[0,1];var x={valueOf:function(){a[2]=4;return 0;}};assert.sameValue(a.indexOf(4,x),-1);"# = some true := by kernel_rfl

theorem offsetAfterLengthWrong : checked r#"var a=[0,1];var x={valueOf:function(){a[2]=4;return 0;}};assert.sameValue(a.indexOf(4,x),2);"# = some false := by kernel_rfl

theorem getterBeforeOffset : checked r#"var x=false;var a={0:3};Object.defineProperty(a,"length",{get:function(){x=true;return 1;}});var y={valueOf:function(){if(x){return 0;}else{return 1;}}};assert.sameValue([].includes.call(a,3,y),true);"# = some true := by kernel_rfl

theorem getterBeforeOffsetWrong : checked r#"var x=false;var a={0:3};Object.defineProperty(a,"length",{get:function(){x=true;return 1;}});var y={valueOf:function(){if(x){return 0;}else{return 1;}}};assert.sameValue([].includes.call(a,3,y),false);"# = some false := by kernel_rfl

theorem fallback : checked r#"var x=false;var y={valueOf:function(){x=true;return this;},toString:function(){if(x){return 1;}else{return 0;}}};assert.sameValue([7,7].indexOf(7,y),1);"# = some true := by kernel_rfl

theorem fallbackWrong : checked r#"var x=false;var y={valueOf:function(){x=true;return this;},toString:function(){if(x){return 1;}else{return 0;}}};assert.sameValue([7,7].indexOf(7,y),0);"# = some false := by kernel_rfl

theorem avoidFallback : checked r#"var x=false;var y={valueOf:function(){return 1;},toString:function(){x=true;return 0;}};assert.sameValue([1,1].indexOf(1,y),1);assert.sameValue(x,false);"# = some true := by kernel_rfl

theorem avoidFallbackWrong : checked r#"var x=false;var y={valueOf:function(){return 1;},toString:function(){x=true;return 0;}};assert.sameValue([1,1].indexOf(1,y),1);assert.sameValue(x,true);"# = some false := by kernel_rfl

theorem noOffset : checked r#"var calls=0;var y={valueOf:function(){calls++;throw new Error();}};assert.sameValue([].includes(7,y),false);assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem noOffsetWrong : checked r#"var calls=0;var y={valueOf:function(){calls++;throw new Error();}};assert.sameValue([].includes(7,y),false);assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem primitiveFailure : checked r#"var x=false;var y={valueOf:function(){return {};},toString:function(){x=true;return {};}};assert.throws(TypeError,function(){[1].indexOf(1,y);});assert.sameValue(x,true);"# = some true := by kernel_rfl

theorem primitiveFailureWrong : checked r#"var x=false;var y={valueOf:function(){return {};},toString:function(){x=true;return {};}};assert.throws(TypeError,function(){[1].indexOf(1,y);});assert.sameValue(x,false);"# = some false := by kernel_rfl

theorem partialWrite : checked r#"var a=[0,1];Object.defineProperty(a,"0",{get:function(){a[1]=7;throw new RangeError();}});assert.throws(RangeError,function(){a.indexOf(1);});assert.sameValue(a[1],7);"# = some true := by kernel_rfl

theorem partialWriteWrong : checked r#"var a=[0,1];Object.defineProperty(a,"0",{get:function(){a[1]=7;throw new RangeError();}});assert.throws(RangeError,function(){a.indexOf(1);});assert.sameValue(a[1],1);"# = some false := by kernel_rfl

theorem abruptStop : checked r#"var x=false;var a=[0,1];Object.defineProperty(a,"0",{get:function(){throw new TypeError();}});Object.defineProperty(a,"1",{get:function(){x=true;return 1;}});assert.throws(TypeError,function(){a.includes(1);});assert.sameValue(x,false);"# = some true := by kernel_rfl

theorem abruptStopWrong : checked r#"var x=false;var a=[0,1];Object.defineProperty(a,"0",{get:function(){throw new TypeError();}});Object.defineProperty(a,"1",{get:function(){x=true;return 1;}});assert.throws(TypeError,function(){a.includes(1);});assert.sameValue(x,true);"# = some false := by kernel_rfl

theorem valueOfThrows : checked r#"var x=false;var a={length:{valueOf:function(){x=true;throw new TypeError();}}};assert.throws(TypeError,function(){[].includes.call(a,1);});assert.sameValue(x,true);"# = some true := by kernel_rfl

theorem valueOfThrowsWrong : checked r#"var x=false;var a={length:{valueOf:function(){x=true;throw new TypeError();}}};assert.throws(TypeError,function(){[].includes.call(a,1);});assert.sameValue(x,false);"# = some false := by kernel_rfl

theorem nestedException : checked r#"var calls=0;var a={};Object.defineProperty(a,"length",{get:function(){return {valueOf:function(){calls++;throw new Test262Error();}};}});assert.throws(Test262Error,function(){[].indexOf.call(a,1);});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem nestedExceptionWrong : checked r#"var calls=0;var a={};Object.defineProperty(a,"length",{get:function(){return {valueOf:function(){calls++;throw new Test262Error();}};}});assert.throws(Test262Error,function(){[].indexOf.call(a,1);});assert.sameValue(calls,0);"# = some false := by kernel_rfl

end JsProof.Test262.SearchEffects.Controls

#print axioms JsProof.Test262.SearchEffects.Controls.inheritedReceiver
#print axioms JsProof.Test262.SearchEffects.Controls.inheritedReceiverWrong
#print axioms JsProof.Test262.SearchEffects.Controls.prototypeGetter
#print axioms JsProof.Test262.SearchEffects.Controls.prototypeGetterWrong
#print axioms JsProof.Test262.SearchEffects.Controls.setterOnly
#print axioms JsProof.Test262.SearchEffects.Controls.setterOnlyWrong
#print axioms JsProof.Test262.SearchEffects.Controls.ownSetterShadows
#print axioms JsProof.Test262.SearchEffects.Controls.ownSetterShadowsWrong
#print axioms JsProof.Test262.SearchEffects.Controls.readOnlyDefinition
#print axioms JsProof.Test262.SearchEffects.Controls.readOnlyDefinitionWrong
#print axioms JsProof.Test262.SearchEffects.Controls.earlyExit
#print axioms JsProof.Test262.SearchEffects.Controls.earlyExitWrong
#print axioms JsProof.Test262.SearchEffects.Controls.getterIndices
#print axioms JsProof.Test262.SearchEffects.Controls.getterIndicesWrong
#print axioms JsProof.Test262.SearchEffects.Controls.laterDeletion
#print axioms JsProof.Test262.SearchEffects.Controls.laterDeletionWrong
#print axioms JsProof.Test262.SearchEffects.Controls.uncoveredPrototype
#print axioms JsProof.Test262.SearchEffects.Controls.uncoveredPrototypeWrong
#print axioms JsProof.Test262.SearchEffects.Controls.freshGetter
#print axioms JsProof.Test262.SearchEffects.Controls.freshGetterWrong
#print axioms JsProof.Test262.SearchEffects.Controls.captureLength
#print axioms JsProof.Test262.SearchEffects.Controls.captureLengthWrong
#print axioms JsProof.Test262.SearchEffects.Controls.arrayShrink
#print axioms JsProof.Test262.SearchEffects.Controls.arrayShrinkWrong
#print axioms JsProof.Test262.SearchEffects.Controls.offsetAfterLength
#print axioms JsProof.Test262.SearchEffects.Controls.offsetAfterLengthWrong
#print axioms JsProof.Test262.SearchEffects.Controls.getterBeforeOffset
#print axioms JsProof.Test262.SearchEffects.Controls.getterBeforeOffsetWrong
#print axioms JsProof.Test262.SearchEffects.Controls.fallback
#print axioms JsProof.Test262.SearchEffects.Controls.fallbackWrong
#print axioms JsProof.Test262.SearchEffects.Controls.avoidFallback
#print axioms JsProof.Test262.SearchEffects.Controls.avoidFallbackWrong
#print axioms JsProof.Test262.SearchEffects.Controls.noOffset
#print axioms JsProof.Test262.SearchEffects.Controls.noOffsetWrong
#print axioms JsProof.Test262.SearchEffects.Controls.primitiveFailure
#print axioms JsProof.Test262.SearchEffects.Controls.primitiveFailureWrong
#print axioms JsProof.Test262.SearchEffects.Controls.partialWrite
#print axioms JsProof.Test262.SearchEffects.Controls.partialWriteWrong
#print axioms JsProof.Test262.SearchEffects.Controls.abruptStop
#print axioms JsProof.Test262.SearchEffects.Controls.abruptStopWrong
#print axioms JsProof.Test262.SearchEffects.Controls.valueOfThrows
#print axioms JsProof.Test262.SearchEffects.Controls.valueOfThrowsWrong
#print axioms JsProof.Test262.SearchEffects.Controls.nestedException
#print axioms JsProof.Test262.SearchEffects.Controls.nestedExceptionWrong

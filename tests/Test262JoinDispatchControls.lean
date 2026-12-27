import Test262Join
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JoinScripts.DispatchControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem customThis : checked r#"var x={join(){return this;}};assert.sameValue(Array.prototype.toString.call(x),x);"# = some true := by kernel_rfl

theorem customThisWrong : checked r#"var x={join(){return this;}};assert.sameValue(Array.prototype.toString.call(x),undefined);"# = some false := by kernel_rfl

theorem customBoolean : checked r#"assert.sameValue(Array.prototype.toString.call({join(){return false;}}),false);"# = some true := by kernel_rfl

theorem customBooleanWrong : checked r#"assert.sameValue(Array.prototype.toString.call({join(){return false;}}),'false');"# = some false := by kernel_rfl

theorem customHeap : checked r#"var y=[0];var x=[];x.join=function(){y[0]=1;return 7;};x.toString();assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem customHeapWrong : checked r#"var y=[0];var x=[];x.join=function(){y[0]=1;return 7;};x.toString();assert.sameValue(y[0],0);"# = some false := by kernel_rfl

theorem customGetter : checked r#"var y=[0];var x={get join(){y[0]=1;return false;}};Array.prototype.toString.call(x);assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem customGetterWrong : checked r#"var y=[0];var x={get join(){y[0]=1;return false;}};Array.prototype.toString.call(x);assert.sameValue(y[0],0);"# = some false := by kernel_rfl

theorem deleted : checked r#"var x=[1];x.join=0;delete x.join;assert.sameValue(x.toString(),'1');"# = some true := by kernel_rfl

theorem deletedWrong : checked r#"var x=[1];x.join=0;delete x.join;assert.sameValue(x.toString(),'[object Array]');"# = some false := by kernel_rfl

theorem inheritedGetter : checked r#"Object.defineProperty(Array.prototype,0,{get(){return 3;},configurable:true});var x=[,2];var y=x.join();delete Array.prototype[0];assert.sameValue(y,'3,2');"# = some true := by kernel_rfl

theorem inheritedGetterWrong : checked r#"Object.defineProperty(Array.prototype,0,{get(){return 3;},configurable:true});var x=[,2];var y=x.join();delete Array.prototype[0];assert.sameValue(y,',2');"# = some false := by kernel_rfl

theorem extraArguments : checked r#"var x=[1];Object.defineProperty(x,0,{get(){y[0]=4;return 7;}});var y=[0,1];assert.sameValue(y.join(':',x[0]),'4:1');"# = some true := by kernel_rfl

theorem extraArgumentsWrong : checked r#"var x=[1];Object.defineProperty(x,0,{get(){y[0]=4;return 7;}});var y=[0,1];assert.sameValue(y.join(':',x[0]),'0:1');"# = some false := by kernel_rfl

theorem throwsSymbol : checked r#"assert.throws(TypeError,function(){[Symbol()].join();});"# = some true := by kernel_rfl

theorem throwsSymbolWrong : checked r#"assert.throws(RangeError,function(){[Symbol()].join();});"# = some false := by kernel_rfl

theorem separatorSymbol : checked r#"assert.throws(TypeError,function(){[].join(Symbol());});"# = some true := by kernel_rfl

theorem separatorSymbolWrong : checked r#"assert.throws(RangeError,function(){[].join(Symbol());});"# = some false := by kernel_rfl

theorem nullReceiver : checked r#"assert.throws(TypeError,function(){Array.prototype.join.call(null);});"# = some true := by kernel_rfl

theorem nullReceiverWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.join.call(null);});"# = some false := by kernel_rfl

theorem undefinedReceiver : checked r#"assert.throws(TypeError,function(){Array.prototype.toString.call(undefined);});"# = some true := by kernel_rfl

theorem undefinedReceiverWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.toString.call(undefined);});"# = some false := by kernel_rfl

theorem invalidHook : checked r#"var x={toString:null,valueOf:null};assert.throws(TypeError,function(){[x].join();});"# = some true := by kernel_rfl

theorem invalidHookWrong : checked r#"var x={toString:null,valueOf:null};assert.throws(RangeError,function(){[x].join();});"# = some false := by kernel_rfl

theorem twoObjects : checked r#"var x={toString(){return {};},valueOf(){return {};}};assert.throws(TypeError,function(){[x].join();});"# = some true := by kernel_rfl

theorem twoObjectsWrong : checked r#"var x={toString(){return {};},valueOf(){return {};}};assert.throws(RangeError,function(){[x].join();});"# = some false := by kernel_rfl

theorem abruptSeparator : checked r#"var x={toString(){throw new RangeError();}};assert.throws(RangeError,function(){[].join(x);});"# = some true := by kernel_rfl

theorem abruptSeparatorWrong : checked r#"var x={toString(){throw new RangeError();}};assert.throws(TypeError,function(){[].join(x);});"# = some false := by kernel_rfl

theorem abruptElement : checked r#"var x={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){[x].join();});"# = some true := by kernel_rfl

theorem abruptElementWrong : checked r#"var x={toString(){throw new Test262Error();}};assert.throws(TypeError,function(){[x].join();});"# = some false := by kernel_rfl

theorem abruptMethod : checked r#"var x={get join(){throw new RangeError();}};assert.throws(RangeError,function(){Array.prototype.toString.call(x);});"# = some true := by kernel_rfl

theorem abruptMethodWrong : checked r#"var x={get join(){throw new RangeError();}};assert.throws(TypeError,function(){Array.prototype.toString.call(x);});"# = some false := by kernel_rfl

theorem abruptDispatch : checked r#"var x={join(){throw new TypeError();}};assert.throws(TypeError,function(){Array.prototype.toString.call(x);});"# = some true := by kernel_rfl

theorem abruptDispatchWrong : checked r#"var x={join(){throw new TypeError();}};assert.throws(RangeError,function(){Array.prototype.toString.call(x);});"# = some false := by kernel_rfl

theorem abruptArrayJoin : checked r#"var x=[1];x.join=function(){throw new Test262Error();};assert.throws(Test262Error,function(){x.toString();});"# = some true := by kernel_rfl

theorem abruptArrayJoinWrong : checked r#"var x=[1];x.join=function(){throw new Test262Error();};assert.throws(TypeError,function(){x.toString();});"# = some false := by kernel_rfl

theorem abruptNested : checked r#"var x=[];x.join=function(){return {};};assert.throws(TypeError,function(){[x].join();});"# = some true := by kernel_rfl

theorem abruptNestedWrong : checked r#"var x=[];x.join=function(){return {};};assert.throws(RangeError,function(){[x].join();});"# = some false := by kernel_rfl

theorem hugeGetter : checked r#"var x={length:5000,get 0(){throw new RangeError();}};assert.throws(RangeError,function(){Array.prototype.join.call(x);});"# = some true := by kernel_rfl

theorem hugeGetterWrong : checked r#"var x={length:5000,get 0(){throw new RangeError();}};assert.throws(TypeError,function(){Array.prototype.join.call(x);});"# = some false := by kernel_rfl

theorem lengthBigint : checked r#"assert.throws(TypeError,function(){Array.prototype.join.call({length:4n});});"# = some true := by kernel_rfl

theorem lengthBigintWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.join.call({length:4n});});"# = some false := by kernel_rfl

theorem lengthSymbol : checked r#"assert.throws(TypeError,function(){Array.prototype.join.call({length:Symbol()});});"# = some true := by kernel_rfl

theorem lengthSymbolWrong : checked r#"assert.throws(RangeError,function(){Array.prototype.join.call({length:Symbol()});});"# = some false := by kernel_rfl

theorem lengthFault : checked r#"var x={};x.join=Array.prototype.join;x.length={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){x.join();});"# = some true := by kernel_rfl

theorem lengthFaultWrong : checked r#"var x={};x.join=Array.prototype.join;x.length={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){x.join();});"# = some false := by kernel_rfl

end JsProof.Test262.JoinScripts.DispatchControls

#print axioms JsProof.Test262.JoinScripts.DispatchControls.customThis
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customThisWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customBoolean
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customBooleanWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customHeap
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customHeapWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customGetter
#print axioms JsProof.Test262.JoinScripts.DispatchControls.customGetterWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.deleted
#print axioms JsProof.Test262.JoinScripts.DispatchControls.deletedWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.inheritedGetter
#print axioms JsProof.Test262.JoinScripts.DispatchControls.inheritedGetterWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.extraArguments
#print axioms JsProof.Test262.JoinScripts.DispatchControls.extraArgumentsWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.throwsSymbol
#print axioms JsProof.Test262.JoinScripts.DispatchControls.throwsSymbolWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.separatorSymbol
#print axioms JsProof.Test262.JoinScripts.DispatchControls.separatorSymbolWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.nullReceiver
#print axioms JsProof.Test262.JoinScripts.DispatchControls.nullReceiverWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.undefinedReceiver
#print axioms JsProof.Test262.JoinScripts.DispatchControls.undefinedReceiverWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.invalidHook
#print axioms JsProof.Test262.JoinScripts.DispatchControls.invalidHookWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.twoObjects
#print axioms JsProof.Test262.JoinScripts.DispatchControls.twoObjectsWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptSeparator
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptSeparatorWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptElement
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptElementWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptMethod
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptMethodWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptDispatch
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptDispatchWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptArrayJoin
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptArrayJoinWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptNested
#print axioms JsProof.Test262.JoinScripts.DispatchControls.abruptNestedWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.hugeGetter
#print axioms JsProof.Test262.JoinScripts.DispatchControls.hugeGetterWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthBigint
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthBigintWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthSymbol
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthSymbolWrong
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthFault
#print axioms JsProof.Test262.JoinScripts.DispatchControls.lengthFaultWrong

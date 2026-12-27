import Test262Join
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JoinScripts.HookControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem nestedJoin : checked r#"var x=[1,2];x.join=function(){return 17;};assert.sameValue([x].join(),'17');"# = some true := by kernel_rfl

theorem nestedJoinWrong : checked r#"var x=[1,2];x.join=function(){return 17;};assert.sameValue([x].join(),'1,2');"# = some false := by kernel_rfl

theorem plainElement : checked r#"var x={valueOf(){return 3;}};assert.sameValue([x].join(),'[object Object]');"# = some true := by kernel_rfl

theorem plainElementWrong : checked r#"var x={valueOf(){return 3;}};assert.sameValue([x].join(),'3');"# = some false := by kernel_rfl

theorem hintString : checked r#"var x={valueOf(){throw new TypeError();},toString(){return '*';}};assert.sameValue([1,2].join(x),'1*2');"# = some true := by kernel_rfl

theorem hintStringWrong : checked r#"var x={valueOf(){throw new TypeError();},toString(){return '*';}};assert.sameValue([1,2].join(x),'1,2');"# = some false := by kernel_rfl

theorem hintFallback : checked r#"var x={toString(){return {};},valueOf(){return '+';}};assert.sameValue([1,2].join(x),'1+2');"# = some true := by kernel_rfl

theorem hintFallbackWrong : checked r#"var x={toString(){return {};},valueOf(){return '+';}};assert.sameValue([1,2].join(x),'1[object Object]2');"# = some false := by kernel_rfl

theorem hookNull : checked r#"var x={toString:null,valueOf(){return 3;}};assert.sameValue([x].join(),'3');"# = some true := by kernel_rfl

theorem hookNullWrong : checked r#"var x={toString:null,valueOf(){return 3;}};assert.sameValue([x].join(),'null');"# = some false := by kernel_rfl

theorem hookUndefined : checked r#"var x={toString(){return undefined;}};assert.sameValue([x].join(),'undefined');"# = some true := by kernel_rfl

theorem hookUndefinedWrong : checked r#"var x={toString(){return undefined;}};assert.sameValue([x].join(),'');"# = some false := by kernel_rfl

theorem hookNullResult : checked r#"var x={toString(){return null;}};assert.sameValue([x].join(),'null');"# = some true := by kernel_rfl

theorem hookNullResultWrong : checked r#"var x={toString(){return null;}};assert.sameValue([x].join(),'');"# = some false := by kernel_rfl

theorem namedMethod : checked r#"var obj={toString:function(){return 'number';}};assert.sameValue([obj].join(),'number');"# = some true := by kernel_rfl

theorem namedMethodWrong : checked r#"var obj={toString:function(){return 'number';}};assert.sameValue([obj].join(),'[object Object]');"# = some false := by kernel_rfl

theorem hintLength : checked r#"var obj={};obj.join=Array.prototype.join;obj.length={valueOf(){return 2;},toString(){return 5;}};assert.sameValue(obj.join(),',');"# = some true := by kernel_rfl

theorem hintLengthWrong : checked r#"var obj={};obj.join=Array.prototype.join;obj.length={valueOf(){return 2;},toString(){return 5;}};assert.sameValue(obj.join(),',,,,');"# = some false := by kernel_rfl

theorem beforeGet : checked r#"var x=['a','b'];var y={toString(){x[0]='x';return ':';}};assert.sameValue(x.join(y),'x:b');"# = some true := by kernel_rfl

theorem beforeGetWrong : checked r#"var x=['a','b'];var y={toString(){x[0]='x';return ':';}};assert.sameValue(x.join(y),'a:b');"# = some false := by kernel_rfl

theorem snapshot : checked r#"var x=['a','b'];var y={toString(){x.length=0;return ':';}};assert.sameValue(x.join(y),':');"# = some true := by kernel_rfl

theorem snapshotWrong : checked r#"var x=['a','b'];var y={toString(){x.length=0;return ':';}};assert.sameValue(x.join(y),'');"# = some false := by kernel_rfl

theorem emptyStillConverts : checked r#"var calls=0;var y={toString(){calls++;return ':';}};[].join(y);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem emptyStillConvertsWrong : checked r#"var calls=0;var y={toString(){calls++;return ':';}};[].join(y);assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem once : checked r#"var calls=0;var y={toString(){calls++;return ':';}};[1,2,3,4].join(y);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem onceWrong : checked r#"var calls=0;var y={toString(){calls++;return ':';}};[1,2,3,4].join(y);assert.sameValue(calls,3);"# = some false := by kernel_rfl

theorem readAndConvert : checked r#"var x={toString(){y[1]=5;return 'a';}};var y=[x,2];assert.sameValue(y.join(),'a,5');"# = some true := by kernel_rfl

theorem readAndConvertWrong : checked r#"var x={toString(){y[1]=5;return 'a';}};var y=[x,2];assert.sameValue(y.join(),'a,2');"# = some false := by kernel_rfl

theorem accessor : checked r#"var x=[1,2];Object.defineProperty(x,0,{get(){x[1]=4;return 3;}});assert.sameValue(x.join(),'3,4');"# = some true := by kernel_rfl

theorem accessorWrong : checked r#"var x=[1,2];Object.defineProperty(x,0,{get(){x[1]=4;return 3;}});assert.sameValue(x.join(),'3,2');"# = some false := by kernel_rfl

theorem readLengthOnce : checked r#"var calls=0;var x={get length(){calls++;return 2;}};Array.prototype.join.call(x);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem readLengthOnceWrong : checked r#"var calls=0;var x={get length(){calls++;return 2;}};Array.prototype.join.call(x);assert.sameValue(calls,2);"# = some false := by kernel_rfl

theorem stacked : checked r#"var y=[0];var x={get length(){y[0]=1;return 2;},get 0(){y[0]=3;return 'x';}};var obj={toString(){y[0]=2;return '-';}};Array.prototype.join.call(x,obj);assert.sameValue(y[0],3);"# = some true := by kernel_rfl

theorem stackedWrong : checked r#"var y=[0];var x={get length(){y[0]=1;return 2;},get 0(){y[0]=3;return 'x';}};var obj={toString(){y[0]=2;return '-';}};Array.prototype.join.call(x,obj);assert.sameValue(y[0],2);"# = some false := by kernel_rfl

theorem noLaterRead : checked r#"var y=[0];var x={length:2,get 0(){y[0]=1;throw new RangeError();},get 1(){y[0]=2;return 3;}};assert.throws(RangeError,function(){Array.prototype.join.call(x);});assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem noLaterReadWrong : checked r#"var y=[0];var x={length:2,get 0(){y[0]=1;throw new RangeError();},get 1(){y[0]=2;return 3;}};assert.throws(RangeError,function(){Array.prototype.join.call(x);});assert.sameValue(y[0],2);"# = some false := by kernel_rfl

theorem firstThrows : checked r#"var y=[0];var x={get length(){y[0]=1;throw new Error();}};var obj={toString(){y[0]=2;return '-';}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);"# = some true := by kernel_rfl

theorem firstThrowsWrong : checked r#"var y=[0];var x={get length(){y[0]=1;throw new Error();}};var obj={toString(){y[0]=2;return '-';}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],2);"# = some false := by kernel_rfl

theorem toStringBuiltin : checked r#"assert.sameValue([1,null,2].toString(),'1,,2');"# = some true := by kernel_rfl

theorem toStringBuiltinWrong : checked r#"assert.sameValue([1,null,2].toString(),'1,null,2');"# = some false := by kernel_rfl

theorem noncallable : checked r#"var x=[1];x.join=false;assert.sameValue(x.toString(),'[object Array]');"# = some true := by kernel_rfl

theorem noncallableWrong : checked r#"var x=[1];x.join=false;assert.sameValue(x.toString(),'1');"# = some false := by kernel_rfl

theorem fallbackTag : checked r#"assert.sameValue(Array.prototype.toString.call({join:null}),'[object Object]');"# = some true := by kernel_rfl

theorem fallbackTagWrong : checked r#"assert.sameValue(Array.prototype.toString.call({join:null}),'null');"# = some false := by kernel_rfl

theorem fallbackBoolean : checked r#"assert.sameValue(Array.prototype.toString.call(true),'[object Boolean]');"# = some true := by kernel_rfl

theorem fallbackBooleanWrong : checked r#"assert.sameValue(Array.prototype.toString.call(true),'true');"# = some false := by kernel_rfl

theorem fallbackString : checked r#"assert.sameValue(Array.prototype.toString.call('foo'),'[object String]');"# = some true := by kernel_rfl

theorem fallbackStringWrong : checked r#"assert.sameValue(Array.prototype.toString.call('foo'),'foo');"# = some false := by kernel_rfl

end JsProof.Test262.JoinScripts.HookControls

#print axioms JsProof.Test262.JoinScripts.HookControls.nestedJoin
#print axioms JsProof.Test262.JoinScripts.HookControls.nestedJoinWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.plainElement
#print axioms JsProof.Test262.JoinScripts.HookControls.plainElementWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hintString
#print axioms JsProof.Test262.JoinScripts.HookControls.hintStringWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hintFallback
#print axioms JsProof.Test262.JoinScripts.HookControls.hintFallbackWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hookNull
#print axioms JsProof.Test262.JoinScripts.HookControls.hookNullWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hookUndefined
#print axioms JsProof.Test262.JoinScripts.HookControls.hookUndefinedWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hookNullResult
#print axioms JsProof.Test262.JoinScripts.HookControls.hookNullResultWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.namedMethod
#print axioms JsProof.Test262.JoinScripts.HookControls.namedMethodWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.hintLength
#print axioms JsProof.Test262.JoinScripts.HookControls.hintLengthWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.beforeGet
#print axioms JsProof.Test262.JoinScripts.HookControls.beforeGetWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.snapshot
#print axioms JsProof.Test262.JoinScripts.HookControls.snapshotWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.emptyStillConverts
#print axioms JsProof.Test262.JoinScripts.HookControls.emptyStillConvertsWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.once
#print axioms JsProof.Test262.JoinScripts.HookControls.onceWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.readAndConvert
#print axioms JsProof.Test262.JoinScripts.HookControls.readAndConvertWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.accessor
#print axioms JsProof.Test262.JoinScripts.HookControls.accessorWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.readLengthOnce
#print axioms JsProof.Test262.JoinScripts.HookControls.readLengthOnceWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.stacked
#print axioms JsProof.Test262.JoinScripts.HookControls.stackedWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.noLaterRead
#print axioms JsProof.Test262.JoinScripts.HookControls.noLaterReadWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.firstThrows
#print axioms JsProof.Test262.JoinScripts.HookControls.firstThrowsWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.toStringBuiltin
#print axioms JsProof.Test262.JoinScripts.HookControls.toStringBuiltinWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.noncallable
#print axioms JsProof.Test262.JoinScripts.HookControls.noncallableWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackTag
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackTagWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackBoolean
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackBooleanWrong
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackString
#print axioms JsProof.Test262.JoinScripts.HookControls.fallbackStringWrong

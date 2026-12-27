import Test262Edit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EditScripts.EndControls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem pushLength : checked r#"var x=[0,1];var push=x.push(2,3);assert.sameValue(x[3],3);assert.sameValue(push,4);"# = some true := by kernel_rfl

theorem pushLengthWrong : checked r#"var x=[0,1];var push=x.push(2,3);assert.sameValue(x[3],3);assert.sameValue(push,2);"# = some false := by kernel_rfl

theorem pushAlias : checked r#"var obj={length:2};obj.push=Array.prototype.push;var push=obj.push(4);assert.sameValue(push,3);assert.sameValue(obj[2],4);"# = some true := by kernel_rfl

theorem pushAliasWrong : checked r#"var obj={length:2};obj.push=Array.prototype.push;var push=obj.push(4);assert.sameValue(push,3);assert.sameValue(obj[2],2);"# = some false := by kernel_rfl

theorem pushOverflowPart : checked r#"var x=[];x.length=4294967295;assert.throws(RangeError,function(){x.push(19);});assert.sameValue(x.length,4294967295);assert.sameValue(x[4294967295],19);"# = some true := by kernel_rfl

theorem pushOverflowPartWrong : checked r#"var x=[];x.length=4294967295;assert.throws(RangeError,function(){x.push(19);});assert.sameValue(x.length,4294967295);assert.sameValue(x[4294967295],undefined);"# = some false := by kernel_rfl

theorem pushSafeLimit : checked r#"var obj={length:9007199254740991};assert.throws(TypeError,function(){Array.prototype.push.call(obj,1);});assert.sameValue(obj.hasOwnProperty(9007199254740991),false);"# = some true := by kernel_rfl

theorem pushSafeLimitWrong : checked r#"var obj={length:9007199254740991};assert.throws(TypeError,function(){Array.prototype.push.call(obj,1);});assert.sameValue(obj.hasOwnProperty(9007199254740991),true);"# = some false := by kernel_rfl

theorem pushFrozen : checked r#"var x=[];Object.freeze(x);assert.throws(TypeError,function(){x.push();});assert.sameValue(x.length,0);"# = some true := by kernel_rfl

theorem pushFrozenWrong : checked r#"var x=[];Object.freeze(x);assert.throws(TypeError,function(){x.push();});assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem pushSealed : checked r#"var x=[1];Object.preventExtensions(x);assert.throws(TypeError,function(){x.push(2);});assert.sameValue(x.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem pushSealedWrong : checked r#"var x=[1];Object.preventExtensions(x);assert.throws(TypeError,function(){x.push(2);});assert.sameValue(x.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem pushNoMove : checked r#"var obj={length:1};Object.defineProperty(obj,'0',{get:function(){throw new Error();}});assert.sameValue(Array.prototype.push.call(obj),1);"# = some true := by kernel_rfl

theorem pushNoMoveWrong : checked r#"var obj={length:1};Object.defineProperty(obj,'0',{get:function(){throw new Error();}});assert.sameValue(Array.prototype.push.call(obj),0);"# = some false := by kernel_rfl

theorem unshiftOrder : checked r#"var x=[1,2,3];var unshift=x.unshift(7,8);assert.sameValue(unshift,5);assert.sameValue(x[1],8);assert.sameValue(x[4],3);"# = some true := by kernel_rfl

theorem unshiftOrderWrong : checked r#"var x=[1,2,3];var unshift=x.unshift(7,8);assert.sameValue(unshift,5);assert.sameValue(x[1],8);assert.sameValue(x[4],1);"# = some false := by kernel_rfl

theorem unshiftHole : checked r#"var x=[1,,3];x.unshift(0);assert.sameValue(x[3],3);assert.sameValue(x.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem unshiftHoleWrong : checked r#"var x=[1,,3];x.unshift(0);assert.sameValue(x[3],3);assert.sameValue(x.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem unshiftInherited : checked r#"Array.prototype[1]=7;var x=[1,,3];x.unshift(0);assert.sameValue(x[2],7);assert.sameValue(x.hasOwnProperty(2),true);"# = some true := by kernel_rfl

theorem unshiftInheritedWrong : checked r#"Array.prototype[1]=7;var x=[1,,3];x.unshift(0);assert.sameValue(x[2],7);assert.sameValue(x.hasOwnProperty(2),false);"# = some false := by kernel_rfl

theorem unshiftNoMove : checked r#"var x=[1];Object.defineProperty(x,'0',{get:function(){throw new TypeError();}});assert.sameValue(x.unshift(),1);"# = some true := by kernel_rfl

theorem unshiftNoMoveWrong : checked r#"var x=[1];Object.defineProperty(x,'0',{get:function(){throw new TypeError();}});assert.sameValue(x.unshift(),0);"# = some false := by kernel_rfl

theorem unshiftGetterPartial : checked r#"var x=[1,2,3];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.unshift(0);});assert.sameValue(x[3],3);assert.sameValue(x.length,4);"# = some true := by kernel_rfl

theorem unshiftGetterPartialWrong : checked r#"var x=[1,2,3];Object.defineProperty(x,'1',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.unshift(0);});assert.sameValue(x[3],3);assert.sameValue(x.length,3);"# = some false := by kernel_rfl

theorem unshiftLocked : checked r#"var x=[];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.unshift(1);});assert.sameValue(x.length,0);"# = some true := by kernel_rfl

theorem unshiftLockedWrong : checked r#"var x=[];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.unshift(1);});assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem unshiftOverflow : checked r#"var obj={length:9007199254740991};assert.throws(TypeError,function(){Array.prototype.unshift.call(obj,7);});assert.sameValue(obj.length,9007199254740991);"# = some true := by kernel_rfl

theorem unshiftOverflowWrong : checked r#"var obj={length:9007199254740991};assert.throws(TypeError,function(){Array.prototype.unshift.call(obj,7);});assert.sameValue(obj.length,0);"# = some false := by kernel_rfl

theorem popEmpty : checked r#"var obj={length:-1};var pop=Array.prototype.pop.call(obj);assert.sameValue(pop,undefined);assert.sameValue(obj.length,0);"# = some true := by kernel_rfl

theorem popEmptyWrong : checked r#"var obj={length:-1};var pop=Array.prototype.pop.call(obj);assert.sameValue(pop,undefined);assert.sameValue(obj.length,-1);"# = some false := by kernel_rfl

theorem popInherited : checked r#"Array.prototype[0]=7;var x=[,];var pop=x.pop();assert.sameValue(pop,7);assert.sameValue(x.length,0);assert.sameValue(x[0],7);"# = some true := by kernel_rfl

theorem popInheritedWrong : checked r#"Array.prototype[0]=7;var x=[,];var pop=x.pop();assert.sameValue(pop,7);assert.sameValue(x.length,0);assert.sameValue(x[0],undefined);"# = some false := by kernel_rfl

theorem popValue : checked r#"var x=[1,-0];var pop=x.pop(1,2,3);assert.sameValue(x.length,1);assert.sameValue(pop,-0);"# = some true := by kernel_rfl

theorem popValueWrong : checked r#"var x=[1,-0];var pop=x.pop(1,2,3);assert.sameValue(x.length,1);assert.sameValue(pop,0);"# = some false := by kernel_rfl

theorem popReadThrows : checked r#"var x=[1,2];Object.defineProperty(x,'1',{get:function(){throw new TypeError();}});assert.throws(TypeError,function(){x.pop();});assert.sameValue(x.length,2);"# = some true := by kernel_rfl

theorem popReadThrowsWrong : checked r#"var x=[1,2];Object.defineProperty(x,'1',{get:function(){throw new TypeError();}});assert.throws(TypeError,function(){x.pop();});assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem popPartialDelete : checked r#"var x=[1];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.pop();});assert.sameValue(x.length,1);assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem popPartialDeleteWrong : checked r#"var x=[1];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.pop();});assert.sameValue(x.length,1);assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem shiftOrder : checked r#"var x=[1,2,3];var shift=x.shift();assert.sameValue(shift,1);assert.sameValue(x.length,2);assert.sameValue(x[0],2);"# = some true := by kernel_rfl

theorem shiftOrderWrong : checked r#"var x=[1,2,3];var shift=x.shift();assert.sameValue(shift,1);assert.sameValue(x.length,2);assert.sameValue(x[0],3);"# = some false := by kernel_rfl

theorem shiftErase : checked r#"var x=[0,,2];var shift=x.shift();assert.sameValue(shift,0);assert.sameValue(x.hasOwnProperty(0),false);"# = some true := by kernel_rfl

theorem shiftEraseWrong : checked r#"var x=[0,,2];var shift=x.shift();assert.sameValue(shift,0);assert.sameValue(x.hasOwnProperty(0),true);"# = some false := by kernel_rfl

theorem shiftReadFirst : checked r#"var x=[0,1];Object.defineProperty(x,'0',{get:function(){throw new RangeError();}});Object.defineProperty(x,'1',{get:function(){throw new TypeError();}});assert.throws(RangeError,function(){x.shift();});assert.sameValue(x.length,2);"# = some true := by kernel_rfl

theorem shiftReadFirstWrong : checked r#"var x=[0,1];Object.defineProperty(x,'0',{get:function(){throw new RangeError();}});Object.defineProperty(x,'1',{get:function(){throw new TypeError();}});assert.throws(RangeError,function(){x.shift();});assert.sameValue(x.length,1);"# = some false := by kernel_rfl

theorem shiftGetPartial : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.shift();});assert.sameValue(x[0],1);"# = some true := by kernel_rfl

theorem shiftGetPartialWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{get:function(){throw new RangeError();}});assert.throws(RangeError,function(){x.shift();});assert.sameValue(x[0],0);"# = some false := by kernel_rfl

theorem shiftBlockedDelete : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{value:2,configurable:false});assert.throws(TypeError,function(){x.shift();});assert.sameValue(x[0],1);assert.sameValue(x[1],2);"# = some true := by kernel_rfl

theorem shiftBlockedDeleteWrong : checked r#"var x=[0,1,2];Object.defineProperty(x,'2',{value:2,configurable:false});assert.throws(TypeError,function(){x.shift();});assert.sameValue(x[0],1);assert.sameValue(x[1],1);"# = some false := by kernel_rfl

theorem shiftLock : checked r#"var x=[0,1];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.shift();});assert.sameValue(x.length,2);assert.sameValue(x.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem shiftLockWrong : checked r#"var x=[0,1];Object.defineProperty(x,'length',{writable:false});assert.throws(TypeError,function(){x.shift();});assert.sameValue(x.length,2);assert.sameValue(x.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem legacyElse : checked r#"var obj={};obj.pop=Array.prototype.pop;if(obj.length!==undefined){throw new Test262Error('error');}else{var pop=obj.pop();}obj.length=null
var pop=obj.pop();assert.sameValue(obj.length,0);"# = some true := by kernel_rfl

theorem legacyElseWrong : checked r#"var obj={};obj.pop=Array.prototype.pop;if(obj.length!==undefined){throw new Test262Error('error');}else{var pop=obj.pop();}obj.length=null
var pop=obj.pop();assert.sameValue(obj.length,null);"# = some false := by kernel_rfl

theorem caughtPush : checked r#"var x=[];x.length=4294967295;var push=x.push();try{x.push(19);throw new Test262Error('wrong'+(push));}catch(e){assert.sameValue(e instanceof RangeError,true);}assert.sameValue(x[4294967295],19);"# = some true := by kernel_rfl

theorem caughtPushWrong : checked r#"var x=[];x.length=4294967295;var push=x.push();try{x.push(19);throw new Test262Error('wrong'+(push));}catch(e){assert.sameValue(e instanceof RangeError,true);}assert.sameValue(x[4294967295],undefined);"# = some false := by kernel_rfl

end JsProof.Test262.EditScripts.EndControls

#print axioms JsProof.Test262.EditScripts.EndControls.pushLength
#print axioms JsProof.Test262.EditScripts.EndControls.pushLengthWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushAlias
#print axioms JsProof.Test262.EditScripts.EndControls.pushAliasWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushOverflowPart
#print axioms JsProof.Test262.EditScripts.EndControls.pushOverflowPartWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushSafeLimit
#print axioms JsProof.Test262.EditScripts.EndControls.pushSafeLimitWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushFrozen
#print axioms JsProof.Test262.EditScripts.EndControls.pushFrozenWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushSealed
#print axioms JsProof.Test262.EditScripts.EndControls.pushSealedWrong
#print axioms JsProof.Test262.EditScripts.EndControls.pushNoMove
#print axioms JsProof.Test262.EditScripts.EndControls.pushNoMoveWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftOrder
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftOrderWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftHole
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftHoleWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftInherited
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftInheritedWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftNoMove
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftNoMoveWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftGetterPartial
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftGetterPartialWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftLocked
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftLockedWrong
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftOverflow
#print axioms JsProof.Test262.EditScripts.EndControls.unshiftOverflowWrong
#print axioms JsProof.Test262.EditScripts.EndControls.popEmpty
#print axioms JsProof.Test262.EditScripts.EndControls.popEmptyWrong
#print axioms JsProof.Test262.EditScripts.EndControls.popInherited
#print axioms JsProof.Test262.EditScripts.EndControls.popInheritedWrong
#print axioms JsProof.Test262.EditScripts.EndControls.popValue
#print axioms JsProof.Test262.EditScripts.EndControls.popValueWrong
#print axioms JsProof.Test262.EditScripts.EndControls.popReadThrows
#print axioms JsProof.Test262.EditScripts.EndControls.popReadThrowsWrong
#print axioms JsProof.Test262.EditScripts.EndControls.popPartialDelete
#print axioms JsProof.Test262.EditScripts.EndControls.popPartialDeleteWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftOrder
#print axioms JsProof.Test262.EditScripts.EndControls.shiftOrderWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftErase
#print axioms JsProof.Test262.EditScripts.EndControls.shiftEraseWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftReadFirst
#print axioms JsProof.Test262.EditScripts.EndControls.shiftReadFirstWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftGetPartial
#print axioms JsProof.Test262.EditScripts.EndControls.shiftGetPartialWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftBlockedDelete
#print axioms JsProof.Test262.EditScripts.EndControls.shiftBlockedDeleteWrong
#print axioms JsProof.Test262.EditScripts.EndControls.shiftLock
#print axioms JsProof.Test262.EditScripts.EndControls.shiftLockWrong
#print axioms JsProof.Test262.EditScripts.EndControls.legacyElse
#print axioms JsProof.Test262.EditScripts.EndControls.legacyElseWrong
#print axioms JsProof.Test262.EditScripts.EndControls.caughtPush
#print axioms JsProof.Test262.EditScripts.EndControls.caughtPushWrong

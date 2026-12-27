import Test262Inherited
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.InheritedScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem ordinaryReceiver : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val,idx,obj){return obj===f && obj instanceof Array;}assert.sameValue(f.every(cb),true);assert.sameValue(Array.isArray(f),false);"# = some true := by kernel_rfl

theorem ordinaryReceiverWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val,idx,obj){return obj===f && obj instanceof Array;}assert.sameValue(f.every(cb),true);assert.sameValue(Array.isArray(f),true);"# = some false := by kernel_rfl

theorem defaultMap : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val){return val+1;}var a=f.map(cb);assert.sameValue(a[1],3);assert.sameValue(Array.isArray(f),false);assert.sameValue(Array.isArray(a),true);"# = some true := by kernel_rfl

theorem defaultMapWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val){return val+1;}var a=f.map(cb);assert.sameValue(a[1],3);assert.sameValue(Array.isArray(f),false);assert.sameValue(Array.isArray(a),false);"# = some false := by kernel_rfl

theorem inheritedElements : checked r#"foo.prototype=[4,7];function foo(){}var f=new foo();function cb(val){return val>0;}assert.sameValue(f.every(cb),true);assert.sameValue(f[1],7);assert.sameValue(f.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem inheritedElementsWrong : checked r#"foo.prototype=[4,7];function foo(){}var f=new foo();function cb(val){return val>0;}assert.sameValue(f.every(cb),true);assert.sameValue(f[1],7);assert.sameValue(f.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem ownData : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[1]=9;function cb(x){return x===9;}assert.sameValue(f.some(cb),true);assert.sameValue(f.hasOwnProperty(1),true);"# = some true := by kernel_rfl

theorem ownDataWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[1]=9;function cb(x){return x===9;}assert.sameValue(f.some(cb),true);assert.sameValue(f.hasOwnProperty(1),false);"# = some false := by kernel_rfl

theorem shadowLength : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();f.length=1;var called=0;function cb(){called++;}f.forEach(cb);assert.sameValue(f[2],3);assert.sameValue(called,1);"# = some true := by kernel_rfl

theorem shadowLengthWrong : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();f.length=1;var called=0;function cb(){called++;}f.forEach(cb);assert.sameValue(f[2],3);assert.sameValue(called,3);"# = some false := by kernel_rfl

theorem writeBeyondLength : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[4]=8;function cb(x){return x===8;}assert.sameValue(f.some(cb),false);assert.sameValue(f.length,2);"# = some true := by kernel_rfl

theorem writeBeyondLengthWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[4]=8;function cb(x){return x===8;}assert.sameValue(f.some(cb),false);assert.sameValue(f.length,5);"# = some false := by kernel_rfl

theorem maskedLength : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f.length=undefined;function cb(){return false;}assert.sameValue(f.every(cb),true);"# = some true := by kernel_rfl

theorem maskedLengthWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f.length=undefined;function cb(){return false;}assert.sameValue(f.every(cb),false);"# = some false := by kernel_rfl

theorem shadowedElementDeleted : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[1]=7;function cb(val,idx,obj){if(idx===0)delete obj[1];return val===2;}assert.sameValue(f.some(cb),true);assert.sameValue(f[1],2);"# = some true := by kernel_rfl

theorem shadowedElementDeletedWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f[1]=7;function cb(val,idx,obj){if(idx===0)delete obj[1];return val===2;}assert.sameValue(f.some(cb),true);assert.sameValue(f[1],7);"# = some false := by kernel_rfl

theorem callIdentity : checked r#"foo.prototype=[1];function foo(){}var f=new foo();function cb(val,idx,obj){return this===obj;}assert.sameValue(f.every(cb,f),true);"# = some true := by kernel_rfl

theorem callIdentityWrong : checked r#"foo.prototype=[1];function foo(){}var f=new foo();function cb(val,idx,obj){return this===obj;}assert.sameValue(f.every(cb,f),false);"# = some false := by kernel_rfl

theorem callDirection : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();function cb(x,y){return x+y;}assert.sameValue(f.reduceRight(cb,""),"321");"# = some true := by kernel_rfl

theorem callDirectionWrong : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();function cb(x,y){return x+y;}assert.sameValue(f.reduceRight(cb,""),"123");"# = some false := by kernel_rfl

theorem derivedLength : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();var o={valueOf:function(){f[1]=9;return 2;}};f.length=o;function cb(x){return x===9;}assert.sameValue(f.some(cb),true);"# = some true := by kernel_rfl

theorem derivedLengthWrong : checked r#"foo.prototype=[1,2,3];function foo(){}var f=new foo();var o={valueOf:function(){f[1]=9;return 2;}};f.length=o;function cb(x){return x===9;}assert.sameValue(f.some(cb),false);"# = some false := by kernel_rfl

theorem sparseMap : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x;}var a=f.map(cb);assert.sameValue(a.length,3);assert.sameValue(a.hasOwnProperty(1),false);"# = some true := by kernel_rfl

theorem sparseMapWrong : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x;}var a=f.map(cb);assert.sameValue(a.length,3);assert.sameValue(a.hasOwnProperty(1),true);"# = some false := by kernel_rfl

theorem filterOutput : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x>1;}var a=f.filter(cb);assert(Array.isArray(a));assert.sameValue(a[0],3);assert.sameValue(a.length,1);"# = some true := by kernel_rfl

theorem filterOutputWrong : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x>1;}var a=f.filter(cb);assert(Array.isArray(a));assert.sameValue(a[0],3);assert.sameValue(a.length,3);"# = some false := by kernel_rfl

theorem findHole : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x===undefined;}assert.sameValue(f.findIndex(cb),1);"# = some true := by kernel_rfl

theorem findHoleWrong : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return x===undefined;}assert.sameValue(f.findIndex(cb),-1);"# = some false := by kernel_rfl

theorem findLast : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return true;}assert.sameValue(f.findLast(cb),3);"# = some true := by kernel_rfl

theorem findLastWrong : checked r#"foo.prototype=[1,,3];function foo(){}var f=new foo();function cb(x){return true;}assert.sameValue(f.findLast(cb),1);"# = some false := by kernel_rfl

theorem customGetter : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();Object.defineProperty(f,"0",{get:function(){return this;}});function cb(x){return x===f;}assert.sameValue(f.some(cb),true);"# = some true := by kernel_rfl

theorem customGetterWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();Object.defineProperty(f,"0",{get:function(){return this;}});function cb(x){return x===f;}assert.sameValue(f.some(cb),false);"# = some false := by kernel_rfl

theorem mutationBeforeThrow : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val,idx,obj){obj[0]=7;throw new RangeError();}assert.throws(RangeError,function(){f.forEach(cb);});assert.sameValue(f[0],7);"# = some true := by kernel_rfl

theorem mutationBeforeThrowWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(val,idx,obj){obj[0]=7;throw new RangeError();}assert.throws(RangeError,function(){f.forEach(cb);});assert.sameValue(f[0],1);"# = some false := by kernel_rfl

theorem emptyNoSeed : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f.length=0;function cb(){}assert.throws(TypeError,function(){f.reduce(cb);});assert.sameValue(f.reduce(cb,7),7);"# = some true := by kernel_rfl

theorem emptyNoSeedWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();f.length=0;function cb(){}assert.throws(TypeError,function(){f.reduce(cb);});assert.sameValue(f.reduce(cb,7),1);"# = some false := by kernel_rfl

theorem emptyBadCallback : checked r#"foo.prototype=[1];function foo(){}var f=new foo();f.length=0;assert.throws(TypeError,function(){f.forEach(null);});assert.sameValue(Array.isArray(f),false);"# = some true := by kernel_rfl

theorem emptyBadCallbackWrong : checked r#"foo.prototype=[1];function foo(){}var f=new foo();f.length=0;assert.throws(TypeError,function(){f.forEach(null);});assert.sameValue(Array.isArray(f),true);"# = some false := by kernel_rfl

theorem severalCalls : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(x){return x>0;}function callback(x){return x===2;}assert.sameValue(f.every(cb),true);assert.sameValue(f.findIndex(callback),1);"# = some true := by kernel_rfl

theorem severalCallsWrong : checked r#"foo.prototype=[1,2];function foo(){}var f=new foo();function cb(x){return x>0;}function callback(x){return x===2;}assert.sameValue(f.every(cb),true);assert.sameValue(f.findIndex(callback),0);"# = some false := by kernel_rfl

end JsProof.Test262.InheritedScripts.Controls

#print axioms JsProof.Test262.InheritedScripts.Controls.ordinaryReceiver
#print axioms JsProof.Test262.InheritedScripts.Controls.ordinaryReceiverWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.defaultMap
#print axioms JsProof.Test262.InheritedScripts.Controls.defaultMapWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.inheritedElements
#print axioms JsProof.Test262.InheritedScripts.Controls.inheritedElementsWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.ownData
#print axioms JsProof.Test262.InheritedScripts.Controls.ownDataWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.shadowLength
#print axioms JsProof.Test262.InheritedScripts.Controls.shadowLengthWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.writeBeyondLength
#print axioms JsProof.Test262.InheritedScripts.Controls.writeBeyondLengthWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.maskedLength
#print axioms JsProof.Test262.InheritedScripts.Controls.maskedLengthWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.shadowedElementDeleted
#print axioms JsProof.Test262.InheritedScripts.Controls.shadowedElementDeletedWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.callIdentity
#print axioms JsProof.Test262.InheritedScripts.Controls.callIdentityWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.callDirection
#print axioms JsProof.Test262.InheritedScripts.Controls.callDirectionWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.derivedLength
#print axioms JsProof.Test262.InheritedScripts.Controls.derivedLengthWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.sparseMap
#print axioms JsProof.Test262.InheritedScripts.Controls.sparseMapWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.filterOutput
#print axioms JsProof.Test262.InheritedScripts.Controls.filterOutputWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.findHole
#print axioms JsProof.Test262.InheritedScripts.Controls.findHoleWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.findLast
#print axioms JsProof.Test262.InheritedScripts.Controls.findLastWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.customGetter
#print axioms JsProof.Test262.InheritedScripts.Controls.customGetterWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.mutationBeforeThrow
#print axioms JsProof.Test262.InheritedScripts.Controls.mutationBeforeThrowWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.emptyNoSeed
#print axioms JsProof.Test262.InheritedScripts.Controls.emptyNoSeedWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.emptyBadCallback
#print axioms JsProof.Test262.InheritedScripts.Controls.emptyBadCallbackWrong
#print axioms JsProof.Test262.InheritedScripts.Controls.severalCalls
#print axioms JsProof.Test262.InheritedScripts.Controls.severalCallsWrong

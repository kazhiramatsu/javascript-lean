import Test262ArraySearch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SearchScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem hole : checked r#"assert.sameValue([,].includes(undefined),true); assert.sameValue([,].indexOf(),-1);"# = some true := by kernel_rfl

theorem holeNotOwn : checked r#"assert.sameValue([,].lastIndexOf(),0);"# = some false := by kernel_rfl

theorem explicitUndefined : checked r#"assert.sameValue([undefined].lastIndexOf(),0);"# = some true := by kernel_rfl

theorem explicitMissing : checked r#"assert.sameValue([undefined].indexOf(),-1);"# = some false := by kernel_rfl

theorem inherited : checked r#"Object.prototype[1]=7; assert.sameValue([0,,].indexOf(7),1);"# = some true := by kernel_rfl

theorem inheritedShadowed : checked r#"Array.prototype[0]=true; assert.sameValue([false].indexOf(true),0);"# = some false := by kernel_rfl

theorem nan : checked r#"assert.sameValue([NaN].includes(-NaN),true); assert.sameValue([NaN].indexOf(NaN),-1);"# = some true := by kernel_rfl

theorem nanStrict : checked r#"assert.sameValue([NaN].lastIndexOf(NaN),0);"# = some false := by kernel_rfl

theorem negativeZero : checked r#"assert.sameValue([-0].indexOf(+0),+0);"# = some true := by kernel_rfl

theorem positiveIndex : checked r#"assert.sameValue([-0].lastIndexOf(+0),-0);"# = some false := by kernel_rfl

theorem sameReceiver : checked r#"var a=[1]; a[0]=a; assert.sameValue(a.indexOf(a),0);"# = some true := by kernel_rfl

theorem freshObject : checked r#"var a=[{}]; assert.sameValue(a.includes({}),true);"# = some false := by kernel_rfl

theorem omittedLast : checked r#"assert.sameValue([1,1].lastIndexOf(1),1);"# = some true := by kernel_rfl

theorem explicitLast : checked r#"assert.sameValue([1,1].lastIndexOf(1,undefined),1);"# = some false := by kernel_rfl

theorem negativeOffset : checked r#"assert.sameValue([2,2,2].lastIndexOf(2,-2.9),1);"# = some true := by kernel_rfl

theorem negativeFar : checked r#"assert.sameValue([2,2].lastIndexOf(2,-3),0);"# = some false := by kernel_rfl

theorem emptyBeforeOffset : checked r#"assert.sameValue([].includes(4,Symbol()),false);"# = some true := by kernel_rfl

theorem emptySuppressesTypeError : checked r#"assert.throws(TypeError,function(){ [].indexOf(1,2n); });"# = some false := by kernel_rfl

theorem badOffset : checked r#"assert.throws(TypeError,function(){ [1].lastIndexOf(1,2n); });"# = some true := by kernel_rfl

theorem badOffsetMissing : checked r#"assert.throws(TypeError,function(){ [1].indexOf(Symbol()); });"# = some false := by kernel_rfl

theorem symbolLength : checked r#"assert.throws(TypeError,function(){ [].includes.call({length:Symbol()},0); });"# = some true := by kernel_rfl

theorem receiverIsObject : checked r#"assert.throws(TypeError,function(){ [].lastIndexOf.call({},1); });"# = some false := by kernel_rfl

theorem stringReceiver : checked r#"assert.sameValue([].indexOf.call('abc','b'),1);"# = some true := by kernel_rfl

theorem wrapped : checked r#"assert.sameValue([new Number(0)].indexOf(0),0);"# = some false := by kernel_rfl

theorem oneUnit : checked r#"assert.sameValue([].lastIndexOf.call('\uD83D\uDE00','\uDE00'),1);"# = some true := by kernel_rfl

theorem noCoercion : checked r#"assert.sameValue([].includes.call('123',2),true);"# = some false := by kernel_rfl

theorem arguments : checked r#"assert.sameValue(Array.prototype.indexOf.call([3],3,0,Symbol()),0);"# = some true := by kernel_rfl

theorem thirdIgnored : checked r#"assert.sameValue([3].indexOf(3,0,1),1);"# = some false := by kernel_rfl

theorem cap : checked r#"var a={length:Infinity}; a[9007199254740990]=5; assert.sameValue([].lastIndexOf.call(a,5),9007199254740990);"# = some true := by kernel_rfl

theorem capExcludes : checked r#"var a={length:Infinity}; a[9007199254740991]=5; assert.sameValue([].includes.call(a,5,9007199254740990),true);"# = some false := by kernel_rfl

theorem wrapperProto : checked r#"Boolean.prototype[0]=42; Boolean.prototype.length=1; assert.sameValue([].includes.call(true,42),true);"# = some true := by kernel_rfl

theorem arrayLength : checked r#"var a=[0,2];a.length=1;assert.sameValue(a.lastIndexOf(2),1);"# = some false := by kernel_rfl

theorem radix : checked r#"assert.sameValue([4,4,4].indexOf(4,'0x02'),2);"# = some true := by kernel_rfl

theorem fraction : checked r#"assert.sameValue([4,4,4].indexOf(4,'0002.6'),1);"# = some false := by kernel_rfl

theorem exactObject : checked r#"var x={}; var y=x; assert.sameValue([x].includes(y),true);"# = some true := by kernel_rfl

theorem symbolRef : checked r#"var x=Symbol('s'); assert.sameValue([x].includes(Symbol('s')),true);"# = some false := by kernel_rfl

end JsProof.Test262.SearchScripts.Controls

#print axioms JsProof.Test262.SearchScripts.Controls.hole
#print axioms JsProof.Test262.SearchScripts.Controls.holeNotOwn
#print axioms JsProof.Test262.SearchScripts.Controls.explicitUndefined
#print axioms JsProof.Test262.SearchScripts.Controls.explicitMissing
#print axioms JsProof.Test262.SearchScripts.Controls.inherited
#print axioms JsProof.Test262.SearchScripts.Controls.inheritedShadowed
#print axioms JsProof.Test262.SearchScripts.Controls.nan
#print axioms JsProof.Test262.SearchScripts.Controls.nanStrict
#print axioms JsProof.Test262.SearchScripts.Controls.negativeZero
#print axioms JsProof.Test262.SearchScripts.Controls.positiveIndex
#print axioms JsProof.Test262.SearchScripts.Controls.sameReceiver
#print axioms JsProof.Test262.SearchScripts.Controls.freshObject
#print axioms JsProof.Test262.SearchScripts.Controls.omittedLast
#print axioms JsProof.Test262.SearchScripts.Controls.explicitLast
#print axioms JsProof.Test262.SearchScripts.Controls.negativeOffset
#print axioms JsProof.Test262.SearchScripts.Controls.negativeFar
#print axioms JsProof.Test262.SearchScripts.Controls.emptyBeforeOffset
#print axioms JsProof.Test262.SearchScripts.Controls.emptySuppressesTypeError
#print axioms JsProof.Test262.SearchScripts.Controls.badOffset
#print axioms JsProof.Test262.SearchScripts.Controls.badOffsetMissing
#print axioms JsProof.Test262.SearchScripts.Controls.symbolLength
#print axioms JsProof.Test262.SearchScripts.Controls.receiverIsObject
#print axioms JsProof.Test262.SearchScripts.Controls.stringReceiver
#print axioms JsProof.Test262.SearchScripts.Controls.wrapped
#print axioms JsProof.Test262.SearchScripts.Controls.oneUnit
#print axioms JsProof.Test262.SearchScripts.Controls.noCoercion
#print axioms JsProof.Test262.SearchScripts.Controls.arguments
#print axioms JsProof.Test262.SearchScripts.Controls.thirdIgnored
#print axioms JsProof.Test262.SearchScripts.Controls.cap
#print axioms JsProof.Test262.SearchScripts.Controls.capExcludes
#print axioms JsProof.Test262.SearchScripts.Controls.wrapperProto
#print axioms JsProof.Test262.SearchScripts.Controls.arrayLength
#print axioms JsProof.Test262.SearchScripts.Controls.radix
#print axioms JsProof.Test262.SearchScripts.Controls.fraction
#print axioms JsProof.Test262.SearchScripts.Controls.exactObject
#print axioms JsProof.Test262.SearchScripts.Controls.symbolRef

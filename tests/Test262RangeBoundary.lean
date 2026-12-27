import Test262Range
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RangeScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem invalidThrowLF : accepted "var arr=[-0].toReversed();if(arr[0]!==0){throw\nnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidThrowCR : accepted "var arr=[-0].toReversed();if(arr[0]!==0){throw\rnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidThrowCRLF : accepted "var arr=[-0].toReversed();if(arr[0]!==0){throw\r\nnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidReturn : accepted "var obj={valueOf:function(){return\n1;}};" = false := by kernel_rfl

theorem truncatedLegacy : accepted "if(arr[0]!==2){throw new Test262Error('bad'+(arr[0]));" = false := by kernel_rfl

theorem unreadLegacy : accepted "if(arr[0]!==2){throw new Test262Error('bad'+danger());}" = false := by kernel_rfl

theorem lexicalTwice : accepted "let x=[1];let x=[2];assert.sameValue(x.at(0),2);" = false := by kernel_rfl

theorem lexicalVar : accepted "let x=[1];var x=[2];assert.sameValue(x.at(0),2);" = false := by kernel_rfl

theorem varLexical : accepted "var x=[1];let x=[2];assert.sameValue(x.at(0),2);" = false := by kernel_rfl

theorem varEmpty : accepted "var x;let x=[2];assert.sameValue(x.at(0),2);" = false := by kernel_rfl

theorem lexicalNoInit : accepted "let x;assert.sameValue([0].at(0),0);" = false := by kernel_rfl

theorem shadowIntrinsic : accepted "var Array={};assert.sameValue([0].at(0),0);" = false := by kernel_rfl

theorem shadowAssert : accepted "var assert={};assert.sameValue([0].at(0),0);" = false := by kernel_rfl

theorem shadowUndefined : accepted "var undefined=5;assert.sameValue([0].at(3),undefined);" = false := by kernel_rfl

theorem missingArgs : accepted "var x=[0];var arr=x.copyWithin(1,,2);" = false := by kernel_rfl

theorem trailingAction : accepted "var x=[0];assert.sameValue(x.at(0),0);unknown();" = false := by kernel_rfl

theorem trailingBrace : accepted "var x=[0];assert.sameValue(x.at(0),0);}" = false := by kernel_rfl

theorem invalidCall : accepted "var x=[0];var arr=x.with.call();" = false := by kernel_rfl

theorem invalidArgument : accepted "assert.sameValue([0].at(unknown()),0);" = false := by kernel_rfl

theorem invalidCompare : accepted "assert.compareArray([0].toReversed(),[],callback());" = false := by kernel_rfl

theorem invalidThrowable : accepted "assert.throws(TypeError,function(){[0].reverse();throw new TypeError();});" = false := by kernel_rfl

theorem unsupportedGetter : accepted "var x=[0];Object.defineProperty(x,'0',{get:function(){evil();return 0;}});" = false := by kernel_rfl

theorem unsupportedTrap : accepted "var x=new Proxy([0],{});assert.sameValue(x.at(0),0);" = false := by kernel_rfl

theorem unsupportedSymbol : accepted "var x=[0];x[Symbol('a')]=1;" = false := by kernel_rfl

theorem unsupportedMethod : accepted "assert.sameValue([1].some(callback),true);" = false := by kernel_rfl

theorem invalidASI : accepted "var arr=[1] var x=arr.at(0);" = false := by kernel_rfl

theorem methodAsValue : accepted "var x=[0];var arr=x.toReversed;" = false := by kernel_rfl

theorem rebindIntrinsic : accepted "Array.prototype.reverse=Array.prototype.fill;" = false := by kernel_rfl

theorem unclosedComment : accepted "assert.sameValue([1].at(0),1);/*" = false := by kernel_rfl

theorem dynamicGetterKey : accepted "var x=[];Object.defineProperty(x,length,{get(){return 1;}});" = false := by kernel_rfl

theorem shortGetterReturnLF : accepted "var x=[];Object.defineProperty(x,'1',{get(){return\n1;}});" = false := by kernel_rfl

theorem shortGetterInvalid : accepted "var x=[];Object.defineProperty(x,'1',{get(y){return 1;}});" = false := by kernel_rfl

theorem shortGetterShadow : accepted "var x=[];Object.defineProperty(x,'1',{get(){return 1;},get(){return 2;}});" = false := by kernel_rfl

end JsProof.Test262.RangeScripts.Boundary

#print axioms JsProof.Test262.RangeScripts.Boundary.invalidThrowLF
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidThrowCR
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidThrowCRLF
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidReturn
#print axioms JsProof.Test262.RangeScripts.Boundary.truncatedLegacy
#print axioms JsProof.Test262.RangeScripts.Boundary.unreadLegacy
#print axioms JsProof.Test262.RangeScripts.Boundary.lexicalTwice
#print axioms JsProof.Test262.RangeScripts.Boundary.lexicalVar
#print axioms JsProof.Test262.RangeScripts.Boundary.varLexical
#print axioms JsProof.Test262.RangeScripts.Boundary.varEmpty
#print axioms JsProof.Test262.RangeScripts.Boundary.lexicalNoInit
#print axioms JsProof.Test262.RangeScripts.Boundary.shadowIntrinsic
#print axioms JsProof.Test262.RangeScripts.Boundary.shadowAssert
#print axioms JsProof.Test262.RangeScripts.Boundary.shadowUndefined
#print axioms JsProof.Test262.RangeScripts.Boundary.missingArgs
#print axioms JsProof.Test262.RangeScripts.Boundary.trailingAction
#print axioms JsProof.Test262.RangeScripts.Boundary.trailingBrace
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidCall
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidArgument
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidCompare
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidThrowable
#print axioms JsProof.Test262.RangeScripts.Boundary.unsupportedGetter
#print axioms JsProof.Test262.RangeScripts.Boundary.unsupportedTrap
#print axioms JsProof.Test262.RangeScripts.Boundary.unsupportedSymbol
#print axioms JsProof.Test262.RangeScripts.Boundary.unsupportedMethod
#print axioms JsProof.Test262.RangeScripts.Boundary.invalidASI
#print axioms JsProof.Test262.RangeScripts.Boundary.methodAsValue
#print axioms JsProof.Test262.RangeScripts.Boundary.rebindIntrinsic
#print axioms JsProof.Test262.RangeScripts.Boundary.unclosedComment
#print axioms JsProof.Test262.RangeScripts.Boundary.dynamicGetterKey
#print axioms JsProof.Test262.RangeScripts.Boundary.shortGetterReturnLF
#print axioms JsProof.Test262.RangeScripts.Boundary.shortGetterInvalid
#print axioms JsProof.Test262.RangeScripts.Boundary.shortGetterShadow

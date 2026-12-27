import Test262Edit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EditScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem invalidThrowLF : accepted "var arr=[-0].slice();if(arr[0]!==0){throw\nnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidThrowCR : accepted "var arr=[-0].slice();if(arr[0]!==0){throw\rnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidThrowCRLF : accepted "var arr=[-0].slice();if(arr[0]!==0){throw\r\nnew Test262Error(\"not zero \"+(arr[0]));}" = false := by kernel_rfl

theorem invalidReturn : accepted "var obj={valueOf:function(){return\n1;}};" = false := by kernel_rfl

theorem truncatedLegacy : accepted "if(arr[0]!==2){throw new Test262Error('bad'+(arr[0]));" = false := by kernel_rfl

theorem unreadLegacy : accepted "if(arr[0]!==2){throw new Test262Error('bad'+danger());}" = false := by kernel_rfl

theorem invalidSlice : accepted "var x=[0];var arr=x.slice(1,,2);" = false := by kernel_rfl

theorem callAlias : accepted "var x=[0];var f=x.slice;var arr=f(0);" = false := by kernel_rfl

theorem unknownMethod : accepted "var x=[0];var arr=x.spliceOther(1);" = false := by kernel_rfl

theorem borrowSwap : accepted "var obj={};obj.slice=Array.prototype.splice;" = false := by kernel_rfl

theorem shadowObject : accepted "var Object={};" = false := by kernel_rfl

theorem shadowArray : accepted "var Array={};" = false := by kernel_rfl

theorem shadowTest : accepted "var assert={};" = false := by kernel_rfl

theorem mutateMethod : accepted "Array.prototype.slice=Array.prototype.splice;" = false := by kernel_rfl

theorem mutateSpecies : accepted "var x=[];x.constructor={};" = false := by kernel_rfl

theorem customCtor : accepted "class Other extends Array {}" = false := by kernel_rfl

theorem proxyTarget : accepted "var arr=new Proxy([] , {});" = false := by kernel_rfl

theorem unparsedTail : accepted "var arr=[1].slice();assert.sameValue(arr.length,1);unhandled();" = false := by kernel_rfl

theorem ownPrivate : accepted "assert(x.hasOwnProperty({}));" = false := by kernel_rfl

theorem callback : accepted "function callbackfn(){return 1;}" = false := by kernel_rfl

theorem missingReceiver : accepted "Array.prototype.splice.call();" = false := by kernel_rfl

theorem throwWrapper : accepted "assert.throws(TypeError,function(){x.splice();throw new TypeError();});" = false := by kernel_rfl

theorem malformedCatch : accepted "try{x.push(1);}catch(e){assert.sameValue(e instanceof RangeError,true);}" = false := by kernel_rfl

theorem wrongInstance : accepted "try{x.push(1);throw new Test262Error('bad'+(x));}catch(e){assert.sameValue(e instanceof Date,true);}" = false := by kernel_rfl

theorem catchVariable : accepted "try{x.push(1);throw new Test262Error('bad'+(x));}catch(x){assert.sameValue(e instanceof RangeError,true);}" = false := by kernel_rfl

theorem catchWrongAssertion : accepted "try{x.push(1);throw new Test262Error('bad'+(x));}catch(e){assert.sameValue(e instanceof RangeError,false);}" = false := by kernel_rfl

theorem catchUnsupportedSide : accepted "try{x.push(1);throw new Test262Error('bad'+(x));}catch(e){x.pop();assert.sameValue(e instanceof RangeError,true);}" = false := by kernel_rfl

theorem elseWithoutIf : accepted "var arr=[];else{arr.pop();}" = false := by kernel_rfl

theorem elseUnterminated : accepted "if(x!==1){throw new Test262Error('x');}else{var y=x;" = false := by kernel_rfl

theorem elseUnparsed : accepted "if(x!==1){throw new Test262Error('x');}else{danger();}" = false := by kernel_rfl

theorem elseTrailing : accepted "if(x!==1){throw new Test262Error('x');}else{} }" = false := by kernel_rfl

theorem asiSameLine : accepted "obj.length=null var pop=obj.pop();" = false := by kernel_rfl

theorem asiComment : accepted "obj.length=null /* no line */ var pop=obj.pop();" = false := by kernel_rfl

theorem unsupportedFreeze : accepted "Object.freeze(x,1);" = false := by kernel_rfl

theorem unsupportedSeal : accepted "Object.seal(x);" = false := by kernel_rfl

theorem unsupportedDescriptor : accepted "Object.defineProperty(x,'length',{writable:false,configurable:true});" = false := by kernel_rfl

theorem unsupportedGet : accepted "Object.defineProperty(x,'length',{get(){return 1;}});" = false := by kernel_rfl

theorem unsafeDigits : accepted "var x=[1];x[01]=0;" = false := by kernel_rfl

theorem unsafeBackward : accepted "var x=[];x--.pop();" = false := by kernel_rfl

theorem unexpectedPower : accepted "var x=[];var pop=x.pop(2 ** 53);" = false := by kernel_rfl

theorem badString : accepted "var arr=['\\08'];" = false := by kernel_rfl

theorem unclosedBlock : accepted "var a=[]; /* comment" = false := by kernel_rfl

end JsProof.Test262.EditScripts.Boundary

#print axioms JsProof.Test262.EditScripts.Boundary.invalidThrowLF
#print axioms JsProof.Test262.EditScripts.Boundary.invalidThrowCR
#print axioms JsProof.Test262.EditScripts.Boundary.invalidThrowCRLF
#print axioms JsProof.Test262.EditScripts.Boundary.invalidReturn
#print axioms JsProof.Test262.EditScripts.Boundary.truncatedLegacy
#print axioms JsProof.Test262.EditScripts.Boundary.unreadLegacy
#print axioms JsProof.Test262.EditScripts.Boundary.invalidSlice
#print axioms JsProof.Test262.EditScripts.Boundary.callAlias
#print axioms JsProof.Test262.EditScripts.Boundary.unknownMethod
#print axioms JsProof.Test262.EditScripts.Boundary.borrowSwap
#print axioms JsProof.Test262.EditScripts.Boundary.shadowObject
#print axioms JsProof.Test262.EditScripts.Boundary.shadowArray
#print axioms JsProof.Test262.EditScripts.Boundary.shadowTest
#print axioms JsProof.Test262.EditScripts.Boundary.mutateMethod
#print axioms JsProof.Test262.EditScripts.Boundary.mutateSpecies
#print axioms JsProof.Test262.EditScripts.Boundary.customCtor
#print axioms JsProof.Test262.EditScripts.Boundary.proxyTarget
#print axioms JsProof.Test262.EditScripts.Boundary.unparsedTail
#print axioms JsProof.Test262.EditScripts.Boundary.ownPrivate
#print axioms JsProof.Test262.EditScripts.Boundary.callback
#print axioms JsProof.Test262.EditScripts.Boundary.missingReceiver
#print axioms JsProof.Test262.EditScripts.Boundary.throwWrapper
#print axioms JsProof.Test262.EditScripts.Boundary.malformedCatch
#print axioms JsProof.Test262.EditScripts.Boundary.wrongInstance
#print axioms JsProof.Test262.EditScripts.Boundary.catchVariable
#print axioms JsProof.Test262.EditScripts.Boundary.catchWrongAssertion
#print axioms JsProof.Test262.EditScripts.Boundary.catchUnsupportedSide
#print axioms JsProof.Test262.EditScripts.Boundary.elseWithoutIf
#print axioms JsProof.Test262.EditScripts.Boundary.elseUnterminated
#print axioms JsProof.Test262.EditScripts.Boundary.elseUnparsed
#print axioms JsProof.Test262.EditScripts.Boundary.elseTrailing
#print axioms JsProof.Test262.EditScripts.Boundary.asiSameLine
#print axioms JsProof.Test262.EditScripts.Boundary.asiComment
#print axioms JsProof.Test262.EditScripts.Boundary.unsupportedFreeze
#print axioms JsProof.Test262.EditScripts.Boundary.unsupportedSeal
#print axioms JsProof.Test262.EditScripts.Boundary.unsupportedDescriptor
#print axioms JsProof.Test262.EditScripts.Boundary.unsupportedGet
#print axioms JsProof.Test262.EditScripts.Boundary.unsafeDigits
#print axioms JsProof.Test262.EditScripts.Boundary.unsafeBackward
#print axioms JsProof.Test262.EditScripts.Boundary.unexpectedPower
#print axioms JsProof.Test262.EditScripts.Boundary.badString
#print axioms JsProof.Test262.EditScripts.Boundary.unclosedBlock

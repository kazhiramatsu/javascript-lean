import Test262Callback
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.CallbackScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem returnLF : accepted "function callbackfn(){return\n1;}" = false := by kernel_rfl

theorem returnCR : accepted "function callbackfn(){return\r1;}" = false := by kernel_rfl

theorem returnCRLF : accepted "function callbackfn(){return\r\n1;}" = false := by kernel_rfl

theorem returnGap : accepted "function callbackfn(){return /*\n*/1;}" = false := by kernel_rfl

theorem throwLF : accepted "function callbackfn(){throw\nnew Error();}" = false := by kernel_rfl

theorem postGap : accepted "function callbackfn(){calls\n++;}" = false := by kernel_rfl

theorem shadowBuiltin : accepted "function Array(){}" = false := by kernel_rfl

theorem shadowAssert : accepted "function callbackfn(assert){return true;}" = false := by kernel_rfl

theorem duplicateFormal : accepted "function callbackfn(x,x){return x;}" = false := by kernel_rfl

theorem callbackRebind : accepted "function callbackfn(){}callbackfn=1;" = false := by kernel_rfl

theorem anonymous : accepted "[1].forEach(function(x){return x;});" = false := by kernel_rfl

theorem arrow : accepted "[1].some(x=>x);" = false := by kernel_rfl

theorem literalBoolean : accepted "[1].some(true || false);" = false := by kernel_rfl

theorem nestedCall : accepted "function callbackfn(){return callbackfn();}" = false := by kernel_rfl

theorem ignoredTail : accepted "assert.sameValue([1].some(callbackfn),true);unknown();" = false := by kernel_rfl

theorem unclosedBlock : accepted "function callbackfn(){return 1;/*" = false := by kernel_rfl

theorem unparsedTail : accepted "function callbackfn(){return 1;called++;}" = false := by kernel_rfl

theorem unaryBinding : accepted "function callbackfn(x){return !x===1;}" = false := by kernel_rfl

theorem roundingBoundary : accepted "function callbackfn(x){return x+Number.MAX_SAFE_INTEGER-1;}" = false := by kernel_rfl

theorem powerBoundary : accepted "function callbackfn(x){return x+Math.pow(2,32)-1;}" = false := by kernel_rfl

theorem unsupportedMember : accepted "function callbackfn(x){return x.foo;}" = false := by kernel_rfl

theorem readConstructor : accepted "var a=[];a.constructor=1;" = false := by kernel_rfl

theorem unsafeSpecies : accepted "var a=[];a[Symbol.species]=1;" = false := by kernel_rfl

theorem optionalAccess : accepted "var arr=[];arr?.forEach(callbackfn);" = false := by kernel_rfl

theorem question : accepted "function callbackfn(x){return x?1:0;}" = false := by kernel_rfl

theorem untrackedWrite : accepted "function callbackfn(x){globalThis.result=1;}" = false := by kernel_rfl

theorem shortMixed : accepted "function callbackfn(x){return x || false && true;}" = false := by kernel_rfl

end JsProof.Test262.CallbackScripts.Boundary

#print axioms JsProof.Test262.CallbackScripts.Boundary.returnLF
#print axioms JsProof.Test262.CallbackScripts.Boundary.returnCR
#print axioms JsProof.Test262.CallbackScripts.Boundary.returnCRLF
#print axioms JsProof.Test262.CallbackScripts.Boundary.returnGap
#print axioms JsProof.Test262.CallbackScripts.Boundary.throwLF
#print axioms JsProof.Test262.CallbackScripts.Boundary.postGap
#print axioms JsProof.Test262.CallbackScripts.Boundary.shadowBuiltin
#print axioms JsProof.Test262.CallbackScripts.Boundary.shadowAssert
#print axioms JsProof.Test262.CallbackScripts.Boundary.duplicateFormal
#print axioms JsProof.Test262.CallbackScripts.Boundary.callbackRebind
#print axioms JsProof.Test262.CallbackScripts.Boundary.anonymous
#print axioms JsProof.Test262.CallbackScripts.Boundary.arrow
#print axioms JsProof.Test262.CallbackScripts.Boundary.literalBoolean
#print axioms JsProof.Test262.CallbackScripts.Boundary.nestedCall
#print axioms JsProof.Test262.CallbackScripts.Boundary.ignoredTail
#print axioms JsProof.Test262.CallbackScripts.Boundary.unclosedBlock
#print axioms JsProof.Test262.CallbackScripts.Boundary.unparsedTail
#print axioms JsProof.Test262.CallbackScripts.Boundary.unaryBinding
#print axioms JsProof.Test262.CallbackScripts.Boundary.roundingBoundary
#print axioms JsProof.Test262.CallbackScripts.Boundary.powerBoundary
#print axioms JsProof.Test262.CallbackScripts.Boundary.unsupportedMember
#print axioms JsProof.Test262.CallbackScripts.Boundary.readConstructor
#print axioms JsProof.Test262.CallbackScripts.Boundary.unsafeSpecies
#print axioms JsProof.Test262.CallbackScripts.Boundary.optionalAccess
#print axioms JsProof.Test262.CallbackScripts.Boundary.question
#print axioms JsProof.Test262.CallbackScripts.Boundary.untrackedWrite
#print axioms JsProof.Test262.CallbackScripts.Boundary.shortMixed

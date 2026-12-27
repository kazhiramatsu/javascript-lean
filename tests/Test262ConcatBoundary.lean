import Test262Concat
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ConcatScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem badSymbol : accepted "var x=[];x[Symbol.isArray]=true;" = false := by kernel_rfl

theorem computedUnknown : accepted "var x=[];x[Symbol('x')]=true;" = false := by kernel_rfl

theorem rebind : accepted "var Array=[];" = false := by kernel_rfl

theorem shadow : accepted "var assert=[];" = false := by kernel_rfl

theorem substituteIntrinsic : accepted "Array=Object;" = false := by kernel_rfl

theorem missingCallee : accepted "var x=[].concat.call();" = false := by kernel_rfl

theorem unsupportedProxy : accepted "var x=new Proxy([],{});" = false := by kernel_rfl

theorem unsupportedClass : accepted "class A extends Array {}" = false := by kernel_rfl

theorem unknownFunction : accepted "var x=function(){evil();};" = false := by kernel_rfl

theorem invalidHook : accepted "var x={valueOf:null,valueOf:null};" = false := by kernel_rfl

theorem badGetter : accepted "var x={get 0(z){return 1;}};" = false := by kernel_rfl

theorem splitIncrement : accepted "var x=[];Object.defineProperty(x,'0',{get:function(){x + = 1;}});" = false := by kernel_rfl

theorem throwLF : accepted "var x={get 0(){throw\nnew TypeError();}};" = false := by kernel_rfl

theorem throwCR : accepted "var x={get 0(){throw\rnew TypeError();}};" = false := by kernel_rfl

theorem throwCRLF : accepted "var x={get 0(){throw\r\nnew TypeError();}};" = false := by kernel_rfl

theorem noSemi : accepted "var x=[] assert.sameValue(x.concat(),undefined);" = false := by kernel_rfl

theorem invalidComma : accepted "var x=[];x[0]=1,var obj={};" = false := by kernel_rfl

theorem trailingComma : accepted "var x=[];x[0]=1," = false := by kernel_rfl

theorem unusedArgument : accepted "var x=[];x.concat(callback());" = false := by kernel_rfl

theorem unsafeMessage : accepted "assert.compareArray([].concat(),[],evil());" = false := by kernel_rfl

theorem hiddenThrow : accepted "assert.throws(TypeError,function(){[].concat();throw new TypeError();});" = false := by kernel_rfl

theorem trailingUnsafe : accepted "assert.compareArray([].concat(),[]);bad();" = false := by kernel_rfl

end JsProof.Test262.ConcatScripts.Boundary

#print axioms JsProof.Test262.ConcatScripts.Boundary.badSymbol
#print axioms JsProof.Test262.ConcatScripts.Boundary.computedUnknown
#print axioms JsProof.Test262.ConcatScripts.Boundary.rebind
#print axioms JsProof.Test262.ConcatScripts.Boundary.shadow
#print axioms JsProof.Test262.ConcatScripts.Boundary.substituteIntrinsic
#print axioms JsProof.Test262.ConcatScripts.Boundary.missingCallee
#print axioms JsProof.Test262.ConcatScripts.Boundary.unsupportedProxy
#print axioms JsProof.Test262.ConcatScripts.Boundary.unsupportedClass
#print axioms JsProof.Test262.ConcatScripts.Boundary.unknownFunction
#print axioms JsProof.Test262.ConcatScripts.Boundary.invalidHook
#print axioms JsProof.Test262.ConcatScripts.Boundary.badGetter
#print axioms JsProof.Test262.ConcatScripts.Boundary.splitIncrement
#print axioms JsProof.Test262.ConcatScripts.Boundary.throwLF
#print axioms JsProof.Test262.ConcatScripts.Boundary.throwCR
#print axioms JsProof.Test262.ConcatScripts.Boundary.throwCRLF
#print axioms JsProof.Test262.ConcatScripts.Boundary.noSemi
#print axioms JsProof.Test262.ConcatScripts.Boundary.invalidComma
#print axioms JsProof.Test262.ConcatScripts.Boundary.trailingComma
#print axioms JsProof.Test262.ConcatScripts.Boundary.unusedArgument
#print axioms JsProof.Test262.ConcatScripts.Boundary.unsafeMessage
#print axioms JsProof.Test262.ConcatScripts.Boundary.hiddenThrow
#print axioms JsProof.Test262.ConcatScripts.Boundary.trailingUnsafe

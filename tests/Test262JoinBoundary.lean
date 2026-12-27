import Test262Join
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JoinScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved : accepted "var assert=[];" = false := by kernel_rfl

theorem missingHolder : accepted "assert.sameValue(Array.prototype.join.call(),undefined);" = false := by kernel_rfl

theorem unsupportedProxy : accepted "var x=new Proxy([],{});" = false := by kernel_rfl

theorem classBody : accepted "class A extends Array {}" = false := by kernel_rfl

theorem getterParams : accepted "var x={get join(a){return 3;}};" = false := by kernel_rfl

theorem unknownMethod : accepted "x.join=Array.prototype.sort;" = false := by kernel_rfl

theorem unsupportedCallable : accepted "var x={join(){foo();}};" = false := by kernel_rfl

theorem noDiagnostic : accepted "if(x.join()!=='a'){bad();}" = false := by kernel_rfl

theorem extraDiagnostic : accepted "if(x.join()!=='a'){throw new Test262Error('x');foo();}" = false := by kernel_rfl

theorem badElse : accepted "if(x.join()!=='a'){throw new Test262Error('x');}else{bad();}" = false := by kernel_rfl

theorem wrongElse : accepted "x.join();else{x.join();}" = false := by kernel_rfl

theorem unboundCall : accepted "var x=join(x);" = false := by kernel_rfl

theorem unsafePrototype : accepted "Object.defineProperty(Array.prototype,'toString',{get(){return 7;}});" = false := by kernel_rfl

theorem unsupportedJoinCall : accepted "Object.defineProperty(x,'join',{get(){return foo();}});" = false := by kernel_rfl

theorem splitIncrement : accepted "Object.defineProperty(x,0,{get:function(){x + = 1;}});" = false := by kernel_rfl

theorem throwLF : accepted "var x={get join(){throw\nnew Error();}};" = false := by kernel_rfl

theorem throwCR : accepted "var x={get join(){throw\rnew Error();}};" = false := by kernel_rfl

theorem returnCRLF : accepted "var x={get join(){return\r\n1;}};" = false := by kernel_rfl

theorem lineComment : accepted "var x={get join(){return//note\n1;}};" = false := by kernel_rfl

theorem unterminated : accepted "var x=[1];x.join('s\\');" = false := by kernel_rfl

theorem badAssignment : accepted "var x=null if (x !== null){throw new Test262Error('x');}" = false := by kernel_rfl

theorem sideEffectMessage : accepted "assert.sameValue(x.join(),'x',foo());" = false := by kernel_rfl

theorem extraThrow : accepted "assert.throws(TypeError,function(){x.join();throw new TypeError();});" = false := by kernel_rfl

theorem extraExpression : accepted "assert.sameValue(x.join(),'x');evil();" = false := by kernel_rfl

end JsProof.Test262.JoinScripts.Boundary

#print axioms JsProof.Test262.JoinScripts.Boundary.reserved
#print axioms JsProof.Test262.JoinScripts.Boundary.missingHolder
#print axioms JsProof.Test262.JoinScripts.Boundary.unsupportedProxy
#print axioms JsProof.Test262.JoinScripts.Boundary.classBody
#print axioms JsProof.Test262.JoinScripts.Boundary.getterParams
#print axioms JsProof.Test262.JoinScripts.Boundary.unknownMethod
#print axioms JsProof.Test262.JoinScripts.Boundary.unsupportedCallable
#print axioms JsProof.Test262.JoinScripts.Boundary.noDiagnostic
#print axioms JsProof.Test262.JoinScripts.Boundary.extraDiagnostic
#print axioms JsProof.Test262.JoinScripts.Boundary.badElse
#print axioms JsProof.Test262.JoinScripts.Boundary.wrongElse
#print axioms JsProof.Test262.JoinScripts.Boundary.unboundCall
#print axioms JsProof.Test262.JoinScripts.Boundary.unsafePrototype
#print axioms JsProof.Test262.JoinScripts.Boundary.unsupportedJoinCall
#print axioms JsProof.Test262.JoinScripts.Boundary.splitIncrement
#print axioms JsProof.Test262.JoinScripts.Boundary.throwLF
#print axioms JsProof.Test262.JoinScripts.Boundary.throwCR
#print axioms JsProof.Test262.JoinScripts.Boundary.returnCRLF
#print axioms JsProof.Test262.JoinScripts.Boundary.lineComment
#print axioms JsProof.Test262.JoinScripts.Boundary.unterminated
#print axioms JsProof.Test262.JoinScripts.Boundary.badAssignment
#print axioms JsProof.Test262.JoinScripts.Boundary.sideEffectMessage
#print axioms JsProof.Test262.JoinScripts.Boundary.extraThrow
#print axioms JsProof.Test262.JoinScripts.Boundary.extraExpression

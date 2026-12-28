import Test262Reflexivity
import Test262ResourceIsConstructor

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceIsConstructor.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem ctor : accepts
    "assert.sameValue(isConstructor(AsyncDisposableStack),true);new AsyncDisposableStack();" = true := by kernel_rfl

theorem ordinaryMethod : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),false);\nassert.throws(TypeError, () => { let stack = new DisposableStack({}); new stack.defer(); });" = true := by kernel_rfl

theorem wrongName : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),false);\nassert.throws(TypeError, () => { let stack = new DisposableStack({}); new stack.adopt(); });" = false := by kernel_rfl

theorem wrongExpectation : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),true);\nassert.throws(TypeError, () => { let stack = new DisposableStack({}); new stack.defer(); });" = false := by kernel_rfl

theorem wrongFamily : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),false);\nassert.throws(TypeError, () => { let stack = new AsyncDisposableStack({}); new stack.defer(); });" = false := by kernel_rfl

theorem wrongMode : accepts
    "assert.sameValue(typeof DisposableStack,'function');" = false := by kernel_rfl

theorem wrongArrow : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),false);\nassert.throws(TypeError, ()\n=> { let stack = new DisposableStack({}); new stack.defer(); });" = false := by kernel_rfl

end JsProof.Test262.ResourceIsConstructor.Controls

#print axioms JsProof.Test262.ResourceIsConstructor.pass
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.ctor
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.ordinaryMethod
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.wrongName
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.wrongExpectation
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.wrongFamily
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.wrongMode
#print axioms JsProof.Test262.ResourceIsConstructor.Controls.wrongArrow

import Test262Reflexivity
import Test262ResourceConstruct

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceConstruct.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem withoutNew : accepts
    "assert.throws(TypeError,function(){ AsyncDisposableStack(); });" = true := by kernel_rfl

theorem ordinary : accepts
    "var stack = new DisposableStack(); assert.sameValue(Object.getPrototypeOf(stack), DisposableStack.prototype);" = true := by kernel_rfl

theorem typeofOK : accepts
    "assert.sameValue(typeof AsyncDisposableStack, \"function\");" = true := by kernel_rfl

theorem holder : accepts
    "var proto=Object.getPrototypeOf(DisposableStack.prototype);assert.sameValue(proto,Object.prototype);" = true := by kernel_rfl

theorem mismatched : accepts
    "var stack = new DisposableStack(); assert.sameValue(Object.getPrototypeOf(stack), AsyncDisposableStack.prototype);" = false := by kernel_rfl

theorem noHelper : accepts
    "assert.sameValue(isConstructor(DisposableStack.prototype.defer),false);\nassert.throws(TypeError, () => { let stack = new DisposableStack({}); new stack.defer(); });" = false := by kernel_rfl

theorem newTarget : accepts
    "assert.throws(TypeError,function(){ new DisposableStack(); });" = false := by kernel_rfl

theorem missed : accepts
    "assert.sameValue(typeof DisposableStack, 'function'); unknown();" = false := by kernel_rfl

end JsProof.Test262.ResourceConstruct.Controls

#print axioms JsProof.Test262.ResourceConstruct.pass
#print axioms JsProof.Test262.ResourceConstruct.proved
#print axioms JsProof.Test262.ResourceConstruct.verified
#print axioms JsProof.Test262.ResourceConstruct.probed
#print axioms JsProof.Test262.ResourceConstruct.constructed
#print axioms JsProof.Test262.ResourceConstruct.attempted
#print axioms JsProof.Test262.ResourceConstruct.Controls.withoutNew
#print axioms JsProof.Test262.ResourceConstruct.Controls.ordinary
#print axioms JsProof.Test262.ResourceConstruct.Controls.typeofOK
#print axioms JsProof.Test262.ResourceConstruct.Controls.holder
#print axioms JsProof.Test262.ResourceConstruct.Controls.mismatched
#print axioms JsProof.Test262.ResourceConstruct.Controls.noHelper
#print axioms JsProof.Test262.ResourceConstruct.Controls.newTarget
#print axioms JsProof.Test262.ResourceConstruct.Controls.missed
#print axioms JsProof.Objects.Resources.construct_iff
#print axioms JsProof.Objects.Resources.no_target
#print axioms JsProof.Objects.Resources.prototype
#print axioms JsProof.Objects.Resources.defaulted
#print axioms JsProof.Objects.Resources.interrupted

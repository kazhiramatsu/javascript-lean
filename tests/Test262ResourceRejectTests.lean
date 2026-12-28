import Test262Reflexivity
import Test262ResourceReject

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceReject.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem global : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;asyncTest(async function(){await assert.throwsAsync(TypeError,function(){return disposeAsync.call(1);},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call(null);},\"test\");});" = true := by kernel_rfl

theorem inside : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;await assert.throwsAsync(TypeError,function(){return disposeAsync.call(null);},\"test\");});" = true := by kernel_rfl

theorem wrong_kind : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;var stack=new DisposableStack();await assert.throwsAsync(TypeError,function(){return disposeAsync.call(stack);},\"test\");});" = true := by kernel_rfl

theorem has_slot : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;var stack=new AsyncDisposableStack();await assert.throwsAsync(TypeError,function(){return disposeAsync.call(stack);},\"test\");});" = false := by kernel_rfl

theorem counterfeit : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;asyncTest(async function(){await assert.throwsAsync(TypeError,function(){return disposeAsync.call({['[[AsyncDisposableState]]']:{}});},\"test\");});" = true := by kernel_rfl

theorem same_line : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;await assert.throwsAsync(TypeError,function(){return\ndisposeAsync.call(null);},\"test\");});" = false := by kernel_rfl

theorem no_return : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;await assert.throwsAsync(TypeError,function(){disposeAsync.call(null);},\"test\");});" = false := by kernel_rfl

theorem missing_wait : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;assert.throwsAsync(TypeError,function(){return disposeAsync.call(null);},\"test\");});" = false := by kernel_rfl

theorem wrong_constructor : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;await assert.throwsAsync(ReferenceError,function(){return disposeAsync.call(null);},\"test\");});" = false := by kernel_rfl

theorem not_declared : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;asyncTest(async function(){await assert.throwsAsync(TypeError,function(){return disposeAsync.call(stack);},\"test\");});" = false := by kernel_rfl

theorem no_call : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;var s=Symbol();});" = false := by kernel_rfl

theorem extra : accepts
    "asyncTest(async function(){assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;await assert.throwsAsync(TypeError,function(){return disposeAsync.call(null);},\"test\");});extra();" = false := by kernel_rfl

theorem many : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync,\"function\");var disposeAsync=AsyncDisposableStack.prototype.disposeAsync;asyncTest(async function(){await assert.throwsAsync(TypeError,function(){return disposeAsync.call(1);},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call(null);},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call('x');},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call(true);},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call(false);},\"test\");await assert.throwsAsync(TypeError,function(){return disposeAsync.call(undefined);},\"test\");var s=Symbol();await assert.throwsAsync(TypeError,function(){return disposeAsync.call(s);},\"test\");});" = true := by kernel_rfl

end JsProof.Test262.ResourceReject.Controls

#print axioms JsProof.Test262.ResourceReject.pass
#print axioms JsProof.Test262.ResourceReject.verified
#print axioms JsProof.Test262.ResourceReject.traced
#print axioms JsProof.Test262.ResourceReject.rejected
#print axioms JsProof.Test262.ResourceReject.locality
#print axioms JsProof.Test262.ResourceReject.recent
#print axioms JsProof.Test262.ResourceReject.other
#print axioms JsProof.Test262.ResourceReject.observed
#print axioms JsProof.Test262.ResourceReject.checked_handler
#print axioms JsProof.Test262.ResourceReject.Controls.global
#print axioms JsProof.Test262.ResourceReject.Controls.inside
#print axioms JsProof.Test262.ResourceReject.Controls.wrong_kind
#print axioms JsProof.Test262.ResourceReject.Controls.has_slot
#print axioms JsProof.Test262.ResourceReject.Controls.counterfeit
#print axioms JsProof.Test262.ResourceReject.Controls.same_line
#print axioms JsProof.Test262.ResourceReject.Controls.no_return
#print axioms JsProof.Test262.ResourceReject.Controls.missing_wait
#print axioms JsProof.Test262.ResourceReject.Controls.wrong_constructor
#print axioms JsProof.Test262.ResourceReject.Controls.not_declared
#print axioms JsProof.Test262.ResourceReject.Controls.no_call
#print axioms JsProof.Test262.ResourceReject.Controls.extra
#print axioms JsProof.Test262.ResourceReject.Controls.many

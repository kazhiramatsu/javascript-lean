import Test262Reflexivity
import Test262ResourceStack

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceStack.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem newStack : accepts
    "var stack = new DisposableStack(); assert.sameValue(stack.disposed, false); stack.dispose(); assert.sameValue(stack.disposed, true); stack.dispose();" = true := by kernel_rfl

theorem pendingMove : accepts
    "var stack1 = new AsyncDisposableStack(); var stack2 = stack1.move(); assert.sameValue(stack1.disposed,true); assert.sameValue(stack2.disposed,false); assert(stack1 !== stack2); assert(stack2 instanceof AsyncDisposableStack);" = true := by kernel_rfl

theorem closed : accepts
    "var stack = new AsyncDisposableStack(); stack.disposeAsync(); assert.throws(ReferenceError, function () { stack.adopt(false,null); });" = true := by kernel_rfl

theorem captures : accepts
    "var stack = new AsyncDisposableStack(); var resource = { [Symbol.dispose]() {} }; assert.sameValue(stack.use(resource),resource); stack.defer(async _ => {});" = true := by kernel_rfl

theorem badDisposer : accepts
    "var stack = new AsyncDisposableStack(); assert.throws(TypeError, function () { stack.use({ [Symbol.asyncDispose]: true }); });" = true := by kernel_rfl

theorem symbolIdentity : accepts
    "var stack = new DisposableStack(); var s = Symbol(); assert.sameValue(stack.adopt(s, _ => {}), s);" = true := by kernel_rfl

theorem promise : accepts
    "var stack = new AsyncDisposableStack(); assert.sameValue(Object.getPrototypeOf(stack.disposeAsync()), Promise.prototype); assert.sameValue(stack.disposed, true);" = true := by kernel_rfl

theorem notReopened : accepts
    "var stack = new DisposableStack(); stack.move(); assert.sameValue(stack.disposed, false);" = false := by kernel_rfl

theorem notSame : accepts
    "var stack = new DisposableStack(); assert.sameValue(stack.adopt(Symbol(), _ => {}), Symbol());" = false := by kernel_rfl

theorem wrongThrow : accepts
    "var stack = new DisposableStack(); stack.dispose(); assert.throws(TypeError, function () { stack.defer(null); });" = false := by kernel_rfl

theorem fakeMethod : accepts
    "var stack = new DisposableStack(); stack.disposeAsync();" = false := by kernel_rfl

theorem extraCall : accepts
    "var stack = new AsyncDisposableStack(); stack.disposeAsync(); unknown();" = false := by kernel_rfl

theorem lineBeforeArrow : accepts
    "var stack = new DisposableStack(); stack.defer(_\n=> {});" = false := by kernel_rfl

theorem noSkippedEffects : accepts
    "var stack = new DisposableStack(); stack.defer(_ => {}); stack.dispose();" = false := by kernel_rfl

theorem noBrokenOperator : accepts
    "var stack = new DisposableStack(); var stack2 = stack.move(); assert(stack ! == stack2);" = false := by kernel_rfl

theorem ctorSubstitution : accepts
    "var stack = new DisposableStack(); assert(stack instanceof AsyncDisposableStack);" = false := by kernel_rfl

end JsProof.Test262.ResourceStack.Controls

#print axioms JsProof.Test262.ResourceStack.pass
#print axioms JsProof.Test262.ResourceStack.verified
#print axioms JsProof.Test262.ResourceStack.run_iff
#print axioms JsProof.Test262.ResourceStack.checked
#print axioms JsProof.Test262.ResourceStack.same_step
#print axioms JsProof.Test262.ResourceStack.same_iff
#print axioms JsProof.Test262.ResourceStack.checked_error
#print axioms JsProof.Test262.ResourceStack.instance_chain
#print axioms JsProof.Test262.ResourceStack.call_iff
#print axioms JsProof.Test262.ResourceStack.ref_iff
#print axioms JsProof.Test262.ResourceStack.adopt_order
#print axioms JsProof.Test262.ResourceStack.started
#print axioms JsProof.Test262.ResourceStack.declared
#print axioms JsProof.Test262.ResourceStack.marked
#print axioms JsProof.Test262.ResourceStack.load_iff
#print axioms JsProof.Test262.ResourceStack.inherited
#print axioms JsProof.Test262.ResourceStack.symbolAlias
#print axioms JsProof.Test262.ResourceStack.gate
#print axioms JsProof.Test262.ResourceStack.Controls.newStack
#print axioms JsProof.Test262.ResourceStack.Controls.pendingMove
#print axioms JsProof.Test262.ResourceStack.Controls.closed
#print axioms JsProof.Test262.ResourceStack.Controls.captures
#print axioms JsProof.Test262.ResourceStack.Controls.badDisposer
#print axioms JsProof.Test262.ResourceStack.Controls.symbolIdentity
#print axioms JsProof.Test262.ResourceStack.Controls.promise
#print axioms JsProof.Test262.ResourceStack.Controls.notReopened
#print axioms JsProof.Test262.ResourceStack.Controls.notSame
#print axioms JsProof.Test262.ResourceStack.Controls.wrongThrow
#print axioms JsProof.Test262.ResourceStack.Controls.fakeMethod
#print axioms JsProof.Test262.ResourceStack.Controls.extraCall
#print axioms JsProof.Test262.ResourceStack.Controls.lineBeforeArrow
#print axioms JsProof.Test262.ResourceStack.Controls.noSkippedEffects
#print axioms JsProof.Test262.ResourceStack.Controls.noBrokenOperator
#print axioms JsProof.Test262.ResourceStack.Controls.ctorSubstitution
#print axioms JsProof.Objects.Resources.fetch_iff
#print axioms JsProof.Objects.Resources.chosen
#print axioms JsProof.Objects.Resources.fallback
#print axioms JsProof.Objects.Resources.bad_method
#print axioms JsProof.Objects.Resources.getter_threw
#print axioms JsProof.Objects.Resources.denied
#print axioms JsProof.Objects.Resources.registered
#print axioms JsProof.Objects.Resources.abrupt
#print axioms JsProof.Objects.Resources.null_sync
#print axioms JsProof.Objects.Resources.null_async

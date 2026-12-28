import Test262Reflexivity
import Test262ResourceEffect

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect.Controls

def accepts (wait deep : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any (verify wait deep)
  | .error _ => false

theorem order : accepts false false
    "var stack = new DisposableStack(); var disposed = []; stack.defer(function () { disposed.push(5); }); stack.adopt(8, r => { disposed.push(r); }); stack.dispose(); assert.compareArray(disposed, [8, 5]);" = true := by kernel_rfl

theorem receiver : accepts false false
    "var stack = new DisposableStack(); var resource = { disposed: false, [Symbol.dispose]() { this.disposed = true; } }; stack.use(resource); stack.dispose(); assert.sameValue(resource.disposed, true);" = true := by kernel_rfl

theorem count : accepts false false
    "var stack = new DisposableStack(); var resource = { disposeReadCount: 0, get [Symbol.dispose]() { this.disposeReadCount++; return function () {}; } }; stack.use(resource); stack.dispose(); assert.sameValue(resource.disposeReadCount, 1);" = true := by kernel_rfl

theorem counterexample : accepts false false
    "var stack = new DisposableStack(); var disposed = false; stack.defer(() => { disposed = true; }); stack.dispose(); assert.sameValue(disposed, false);" = false := by kernel_rfl

theorem unbound : accepts false false
    "var stack = new DisposableStack(); stack.defer(() => { disposed = true; }); stack.dispose(); assert.sameValue(disposed, true);" = false := by kernel_rfl

theorem moving : accepts false true
    "var stack = new DisposableStack(); var disposed = []; stack.defer(() => { disposed.push(7); }); var stack1 = stack.move(); stack.dispose(); assert.deepEqual(disposed, []); stack1.dispose(); assert.deepEqual(disposed, [7]);" = true := by kernel_rfl

theorem twice : accepts true false
    "asyncTest(async function () { var stack = new AsyncDisposableStack(); var deferCount = 2; stack.defer(async () => { deferCount++; }); var p1 = stack.disposeAsync(); var p2 = stack.disposeAsync(); await Promise.all([p1, p2]); assert.sameValue(deferCount, 3); });" = true := by kernel_rfl

theorem failed : accepts true false
    "asyncTest(async function () { class MyError extends Error {} var stack = new AsyncDisposableStack(); stack.defer(() => { throw new MyError(); }); await assert.throwsAsync(MyError, async function () { await stack.disposeAsync(); }); });" = true := by kernel_rfl

theorem missing_throw : accepts true false
    "asyncTest(async function () { class MyError extends Error {} var stack = new AsyncDisposableStack(); stack.defer(() => {}); await assert.throwsAsync(MyError, async function () { await stack.disposeAsync(); }); });" = false := by kernel_rfl

theorem misplaced : accepts false false
    "var stack = new AsyncDisposableStack(); var disposed = false; stack.dispose(); assert.sameValue(disposed, false);" = false := by kernel_rfl

end JsProof.Test262.ResourceEffect.Controls

#print axioms JsProof.Test262.ResourceEffect.parsed
#print axioms JsProof.Test262.ResourceEffect.looked_up
#print axioms JsProof.Test262.ResourceEffect.closure
#print axioms JsProof.Test262.ResourceEffect.array_fresh
#print axioms JsProof.Test262.ResourceEffect.Log.executed
#print axioms JsProof.Test262.ResourceEffect.Log.present
#print axioms JsProof.Test262.ResourceEffect.accessed
#print axioms JsProof.Test262.ResourceEffect.counted
#print axioms JsProof.Test262.ResourceEffect.invoked
#print axioms JsProof.Test262.ResourceEffect.captured
#print axioms JsProof.Test262.ResourceEffect.left_first
#print axioms JsProof.Test262.ResourceEffect.resolved
#print axioms JsProof.Test262.ResourceEffect.registered
#print axioms JsProof.Test262.ResourceEffect.Jobs.round_trip
#print axioms JsProof.Test262.ResourceEffect.Jobs.sync_throw
#print axioms JsProof.Test262.ResourceEffect.Jobs.rejected
#print axioms JsProof.Test262.ResourceEffect.Jobs.discarded
#print axioms JsProof.Test262.ResourceEffect.Jobs.segment
#print axioms JsProof.Test262.ResourceEffect.Jobs.followed
#print axioms JsProof.Test262.ResourceEffect.Jobs.head
#print axioms JsProof.Test262.ResourceEffect.Jobs.drained
#print axioms JsProof.Test262.ResourceEffect.Jobs.repeated
#print axioms JsProof.Test262.ResourceEffect.Jobs.entered
#print axioms JsProof.Test262.ResourceEffect.Jobs.started
#print axioms JsProof.Test262.ResourceEffect.Jobs.closed
#print axioms JsProof.Test262.ResourceEffect.Jobs.both_observed
#print axioms JsProof.Test262.ResourceEffect.Jobs.type_error
#print axioms JsProof.Test262.ResourceEffect.Jobs.rejection_observed
#print axioms JsProof.Test262.ResourceEffect.closed
#print axioms JsProof.Test262.ResourceEffect.ancestry
#print axioms JsProof.Test262.ResourceEffect.matched
#print axioms JsProof.Test262.ResourceEffect.nested
#print axioms JsProof.Test262.ResourceEffect.identical
#print axioms JsProof.Test262.ResourceEffect.computed
#print axioms JsProof.Test262.ResourceEffect.compared
#print axioms JsProof.Test262.ResourceEffect.effect
#print axioms JsProof.Test262.ResourceEffect.executed
#print axioms JsProof.Test262.ResourceEffect.verified
#print axioms JsProof.Test262.ResourceEffect.proved
#print axioms JsProof.Test262.ResourceEffect.pass
#print axioms JsProof.Test262.ResourceEffect.Controls.order
#print axioms JsProof.Test262.ResourceEffect.Controls.receiver
#print axioms JsProof.Test262.ResourceEffect.Controls.count
#print axioms JsProof.Test262.ResourceEffect.Controls.counterexample
#print axioms JsProof.Test262.ResourceEffect.Controls.unbound
#print axioms JsProof.Test262.ResourceEffect.Controls.moving
#print axioms JsProof.Test262.ResourceEffect.Controls.twice
#print axioms JsProof.Test262.ResourceEffect.Controls.failed
#print axioms JsProof.Test262.ResourceEffect.Controls.missing_throw
#print axioms JsProof.Test262.ResourceEffect.Controls.misplaced

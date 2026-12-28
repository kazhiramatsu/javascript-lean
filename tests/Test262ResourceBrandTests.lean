import Test262Reflexivity
import Test262ResourceBrand

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceBrand.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem missing : accepts
    "assert.sameValue(typeof DisposableStack.prototype.move, 'function'); var move=DisposableStack.prototype.move; assert.throws(TypeError, function(){ move.call({ [\"[[DisposableState]]\"]: {} }); });" = true := by kernel_rfl

theorem cross : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.use, 'function'); var use=AsyncDisposableStack.prototype.use; var stack = new DisposableStack();assert.throws(TypeError, function(){ use.call(stack); });" = true := by kernel_rfl

theorem primitive : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.use, 'function'); var use=AsyncDisposableStack.prototype.use; assert.throws(TypeError, function(){ use.call(null); });assert.throws(TypeError, function(){ use.call(false); });" = true := by kernel_rfl

theorem getter : accepts
    "var descriptor=Object.getOwnPropertyDescriptor(DisposableStack.prototype,'disposed');var stack = new DisposableStack(); descriptor.get.call(stack);assert.throws(TypeError, function(){ descriptor.get.call([]); });" = true := by kernel_rfl

theorem ownStack : accepts
    "assert.sameValue(typeof DisposableStack.prototype.move, 'function'); var move=DisposableStack.prototype.move; var stack = new DisposableStack();assert.throws(TypeError, function(){ move.call(stack); });" = false := by kernel_rfl

theorem goodGetter : accepts
    "var descriptor=Object.getOwnPropertyDescriptor(DisposableStack.prototype,'disposed');var stack = new DisposableStack();assert.throws(TypeError, function(){ descriptor.get.call(stack); });" = false := by kernel_rfl

theorem wrongSlot : accepts
    "assert.sameValue(typeof DisposableStack.prototype.move, 'function'); var move=DisposableStack.prototype.move; assert.throws(TypeError, function(){ use.call(null); });" = false := by kernel_rfl

theorem wrongError : accepts
    "var descriptor=Object.getOwnPropertyDescriptor(DisposableStack.prototype,'disposed');assert.throws(ReferenceError, function(){ descriptor.get.call(false); });" = false := by kernel_rfl

theorem asyncThrows : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.disposeAsync, 'function'); var disposeAsync=AsyncDisposableStack.prototype.disposeAsync; assert.throws(TypeError, function(){ disposeAsync.call(null); });" = false := by kernel_rfl

theorem notCalled : accepts
    "assert.sameValue(typeof DisposableStack.prototype.move, 'function'); var move=DisposableStack.prototype.move; var stack = new AsyncDisposableStack();" = false := by kernel_rfl

theorem wrongResult : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.use, 'object'); var use=AsyncDisposableStack.prototype.use; assert.throws(TypeError, function(){ use.call(1); });" = false := by kernel_rfl

end JsProof.Test262.ResourceBrand.Controls

#print axioms JsProof.Test262.ResourceBrand.pass
#print axioms JsProof.Test262.ResourceBrand.verified
#print axioms JsProof.Test262.ResourceBrand.trace_iff
#print axioms JsProof.Test262.ResourceBrand.rejected
#print axioms JsProof.Test262.ResourceBrand.prepared
#print axioms JsProof.Test262.ResourceBrand.identity
#print axioms JsProof.Test262.ResourceBuiltin.snapshot_fresh
#print axioms JsProof.Test262.ResourceBuiltin.lookup
#print axioms JsProof.Test262.ResourceBuiltin.distinct
#print axioms JsProof.Test262.ResourceBrand.Controls.missing
#print axioms JsProof.Test262.ResourceBrand.Controls.cross
#print axioms JsProof.Test262.ResourceBrand.Controls.primitive
#print axioms JsProof.Test262.ResourceBrand.Controls.getter
#print axioms JsProof.Test262.ResourceBrand.Controls.ownStack
#print axioms JsProof.Test262.ResourceBrand.Controls.goodGetter
#print axioms JsProof.Test262.ResourceBrand.Controls.wrongSlot
#print axioms JsProof.Test262.ResourceBrand.Controls.wrongError
#print axioms JsProof.Test262.ResourceBrand.Controls.asyncThrows
#print axioms JsProof.Test262.ResourceBrand.Controls.notCalled
#print axioms JsProof.Test262.ResourceBrand.Controls.wrongResult
#print axioms JsProof.Objects.Resources.invalid_iff
#print axioms JsProof.Objects.Resources.Invalid.sync
#print axioms JsProof.Objects.Resources.Invalid.changeNode
#print axioms JsProof.Objects.Resources.Invalid.create
#print axioms JsProof.Objects.Resources.otherKind
#print axioms JsProof.Objects.Resources.forged

import Test262Reflexivity
import Test262ResourceMetadata

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceMetadata.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem arity : accepts
    "verifyProperty(DisposableStack.prototype.defer, 'length', {value: 1, enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem globalThis : accepts
    "assert.sameValue(typeof SuppressedError, 'function'); verifyProperty(this, 'SuppressedError', {enumerable: false, writable: true, configurable: true});" = true := by kernel_rfl

theorem member : accepts
    "assert.sameValue(typeof AsyncDisposableStack.prototype.move, 'function'); verifyProperty(AsyncDisposableStack.prototype, 'move', {enumerable: false, writable: true, configurable: true});" = true := by kernel_rfl

theorem wrongRoot : accepts
    "verifyProperty(DisposableStack.prototype.disposeAsync, 'name', {value: 'disposeAsync', enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem wrongDispose : accepts
    "verifyProperty(AsyncDisposableStack.prototype.dispose, 'length', {value: 0, enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem expected : accepts
    "verifyProperty(AsyncDisposableStack.prototype.defer, 'length', {value: 2, enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem wrongKind : accepts
    "verifyProperty(SuppressedError, 'name', {value: 'Error', enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem lookup : accepts
    "assert.sameValue(typeof DisposableStack.prototype.defer, 'function'); verifyProperty(DisposableStack.prototype, 'move', {enumerable: false, writable: true, configurable: true});" = false := by kernel_rfl

theorem globalRead : accepts
    "assert.sameValue(typeof DisposableStack, 'function'); verifyProperty(this, 'SuppressedError', {enumerable: false, writable: true, configurable: true});" = false := by kernel_rfl

theorem attributes : accepts
    "verifyProperty(DisposableStack.prototype, 'adopt', {enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem getter : accepts
    "verifyProperty(DisposableStack.prototype, 'disposed', {enumerable: false, writable: true, configurable: true});" = false := by kernel_rfl

theorem trailing : accepts
    "verifyProperty(DisposableStack, 'name', {value: 'DisposableStack', enumerable: false, writable: false, configurable: true}); new DisposableStack();" = false := by kernel_rfl

end JsProof.Test262.ResourceMetadata.Controls

#print axioms JsProof.Test262.ResourceMetadata.pass
#print axioms JsProof.Test262.MethodMetadata.stable
#print axioms JsProof.Test262.MethodMetadata.verified
#print axioms JsProof.Test262.ResourceMetadata.Controls.arity
#print axioms JsProof.Test262.ResourceMetadata.Controls.globalThis
#print axioms JsProof.Test262.ResourceMetadata.Controls.member
#print axioms JsProof.Test262.ResourceMetadata.Controls.wrongRoot
#print axioms JsProof.Test262.ResourceMetadata.Controls.wrongDispose
#print axioms JsProof.Test262.ResourceMetadata.Controls.expected
#print axioms JsProof.Test262.ResourceMetadata.Controls.wrongKind
#print axioms JsProof.Test262.ResourceMetadata.Controls.lookup
#print axioms JsProof.Test262.ResourceMetadata.Controls.globalRead
#print axioms JsProof.Test262.ResourceMetadata.Controls.attributes
#print axioms JsProof.Test262.ResourceMetadata.Controls.getter
#print axioms JsProof.Test262.ResourceMetadata.Controls.trailing

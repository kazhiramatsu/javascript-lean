import Test262Reflexivity
import Test262ResourceInspect

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceInspect.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem tagValue : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'DisposableStack',writable:false,configurable:true,enumerable:false});" = true := by kernel_rfl

theorem alias : accepts
    "assert.sameValue(DisposableStack.prototype[Symbol.dispose],DisposableStack.prototype.dispose);verifyProperty(DisposableStack.prototype,Symbol.dispose,{enumerable:false,writable:true,configurable:true});" = true := by kernel_rfl

theorem asyncValue : accepts
    "verifyProperty(AsyncDisposableStack.prototype,Symbol.asyncDispose,{value:AsyncDisposableStack.prototype.disposeAsync,writable:true,enumerable:false,configurable:true,});" = true := by kernel_rfl

theorem frozen : accepts
    "verifyProperty(AsyncDisposableStack,'prototype',{enumerable:false,writable:false,configurable:false});" = true := by kernel_rfl

theorem length : accepts
    "var descriptor = Object.getOwnPropertyDescriptor(AsyncDisposableStack.prototype,'disposed');verifyProperty(descriptor.get,'length',{value:0,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl

theorem getter : accepts
    "var descriptor = Object.getOwnPropertyDescriptor(AsyncDisposableStack.prototype,'disposed');assert.sameValue(typeof descriptor.get,'function'); assert.sameValue(typeof descriptor.set,'undefined'); verifyProperty(AsyncDisposableStack.prototype,'disposed',{enumerable:false,configurable:true});" = true := by kernel_rfl

theorem wrongName : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'Other',writable:false,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem wrongWrite : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'DisposableStack',writable:true,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem duplicate : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'DisposableStack',writable:false,writable:false,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem permanent : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'DisposableStack',writable:false,configurable:false,enumerable:false});" = false := by kernel_rfl

theorem extra : accepts
    "verifyProperty(DisposableStack.prototype, Symbol.toStringTag, {value:'DisposableStack',writable:false,configurable:true,enumerable:false});evil();" = false := by kernel_rfl

end JsProof.Test262.ResourceInspect.Controls

#print axioms JsProof.Test262.ResourceInspect.pass
#print axioms JsProof.Test262.ResourceInspect.verified
#print axioms JsProof.Test262.ResourceInspect.observed
#print axioms JsProof.Test262.ResourceInspect.hidden
#print axioms JsProof.Test262.ResourceInspect.Controls.tagValue
#print axioms JsProof.Test262.ResourceInspect.Controls.alias
#print axioms JsProof.Test262.ResourceInspect.Controls.asyncValue
#print axioms JsProof.Test262.ResourceInspect.Controls.frozen
#print axioms JsProof.Test262.ResourceInspect.Controls.length
#print axioms JsProof.Test262.ResourceInspect.Controls.getter
#print axioms JsProof.Test262.ResourceInspect.Controls.wrongName
#print axioms JsProof.Test262.ResourceInspect.Controls.wrongWrite
#print axioms JsProof.Test262.ResourceInspect.Controls.duplicate
#print axioms JsProof.Test262.ResourceInspect.Controls.permanent
#print axioms JsProof.Test262.ResourceInspect.Controls.extra

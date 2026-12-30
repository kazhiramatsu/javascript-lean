import Test262ErmStack
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmStack.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof AsyncDisposableStack,'function','type');verifyProperty(AsyncDisposableStack,'prototype',{value:AsyncDisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = some true := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'object','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:true,enumerable:false,configurable:false,});" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:true,configurable:false,});" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:true,});" = some false := by kernel_rfl
example : inspect "assert.sameValue(typeof AsyncDisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:AsyncDisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'constructor',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,enumerable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,extra:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof Array,'string','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});" = none := by kernel_rfl
example : inspect "assert.sameValue(typeof DisposableStack,'function','type');verifyProperty(DisposableStack,'prototype',{value:DisposableStack.prototype,writable:false,enumerable:false,configurable:false,});;" = none := by kernel_rfl

end JsProof.Test262.ErmStack.Tests

#print axioms JsProof.Test262.ErmStack.lex
#print axioms JsProof.Test262.ErmStack.Decode.Input
#print axioms JsProof.Test262.ErmStack.Decode.take
#print axioms JsProof.Test262.ErmStack.Decode.word
#print axioms JsProof.Test262.ErmStack.Decode.family
#print axioms JsProof.Test262.ErmStack.Decode.boolean
#print axioms JsProof.Test262.ErmStack.Decode.message
#print axioms JsProof.Test262.ErmStack.Decode.flagField
#print axioms JsProof.Test262.ErmStack.Program
#print axioms JsProof.Test262.ErmStack.parse
#print axioms JsProof.Test262.ErmStack.approved
#print axioms JsProof.Test262.ErmStack.Frozen
#print axioms JsProof.Test262.ErmStack.immutable
#print axioms JsProof.Test262.ErmStack.Runs
#print axioms JsProof.Test262.ErmStack.approved_iff
#print axioms JsProof.Test262.ErmStack.Pass
#print axioms JsProof.Test262.ErmStack.verified
#print axioms JsProof.Test262.ErmStack.Pass.replay

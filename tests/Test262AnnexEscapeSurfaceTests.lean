import Test262AnnexEscapeSurface
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexEscapeSurface.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example (k : AnnexEscape.Native) : (after k).heap.node 2 = some {prototype := some 0} := by cases k <;> rfl
example : inspect false "assert.sameValue(isConstructor(unescape), false, \"custom\"); assert.throws(TypeError,()=>{new unescape(\"\");});" = some true := by kernel_rfl
example : inspect false "assert.sameValue(isConstructor(escape), false, \"custom\"); assert.throws(TypeError,()=>{new escape(\"\");});" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:false,configurable:true});" = some true := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.unescape,\"function\"); assert.sameValue(typeof this['unescape'],'function'); verifyProperty(this,'unescape',{writable:true,enumerable:false,configurable:true});" = some true := by kernel_rfl
example : inspect true "assert.sameValue(isConstructor(unescape), false, \"custom\"); assert.throws(TypeError,()=>{new unescape(\"\");});" = some false := by kernel_rfl
example : inspect false "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:false,configurable:true});" = some false := by kernel_rfl
example : inspect false "assert.sameValue(isConstructor(unescape), true, \"custom\"); assert.throws(TypeError,()=>{new unescape(\"\");});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:false,enumerable:false,configurable:true});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:true,configurable:true});" = some false := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:false,configurable:false});" = some false := by kernel_rfl
example : inspect false "assert.sameValue(isConstructor(unescape), false, \"custom\"); assert.throws(TypeError,()=>{new escape(\"\");});" = none := by kernel_rfl
example : inspect false "assert.sameValue(isConstructor(unescape), false, \"custom\"); assert.throws(RangeError,()=>{new unescape(\"\");});" = none := by kernel_rfl
example : inspect false "assert.sameValue(isConstructor(unescape), false, \"custom\"); assert.throws(TypeError,()=>{new unescape();});" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['unescape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:false,configurable:true});" = none := by kernel_rfl
example : inspect true "assert.sameValue(typeof this.escape,\"function\"); assert.sameValue(typeof this['escape'],'function'); verifyProperty(this,'escape',{writable:true,enumerable:false,configurable:true});f();" = none := by kernel_rfl

end JsProof.Test262.AnnexEscapeSurface.Tests

#print axioms JsProof.Test262.AnnexEscapeSurface.after
#print axioms JsProof.Test262.AnnexEscapeSurface.Checks
#print axioms JsProof.Test262.AnnexEscapeSurface.checks
#print axioms JsProof.Test262.AnnexEscapeSurface.Rejects
#print axioms JsProof.Test262.AnnexEscapeSurface.rejects
#print axioms JsProof.Test262.AnnexEscapeSurface.Program
#print axioms JsProof.Test262.AnnexEscapeSurface.Program.kind
#print axioms JsProof.Test262.AnnexEscapeSurface.lex
#print axioms JsProof.Test262.AnnexEscapeSurface.boolean
#print axioms JsProof.Test262.AnnexEscapeSurface.same
#print axioms JsProof.Test262.AnnexEscapeSurface.property
#print axioms JsProof.Test262.AnnexEscapeSurface.rejected
#print axioms JsProof.Test262.AnnexEscapeSurface.parse
#print axioms JsProof.Test262.AnnexEscapeSurface.approved
#print axioms JsProof.Test262.AnnexEscapeSurface.Runs
#print axioms JsProof.Test262.AnnexEscapeSurface.approved_iff
#print axioms JsProof.Test262.AnnexEscapeSurface.Pass
#print axioms JsProof.Test262.AnnexEscapeSurface.verified
#print axioms JsProof.Test262.AnnexEscapeSurface.Pass.replay
#print axioms JsProof.Test262.AnnexEscapeSurface.Pass.slot

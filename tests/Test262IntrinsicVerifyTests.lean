import Test262IntrinsicVerifyWitness
import Test262Reflexivity

/-!
Synthetic Script regressions. Check symbol identity, repeated reads, descriptor fields and required exceptions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IntrinsicVerify.lexAll
#print axioms JsProof.Test262.IntrinsicVerify.parse
#print axioms JsProof.Test262.IntrinsicVerify.Read.target
#print axioms JsProof.Test262.IntrinsicVerify.Read.extra
#print axioms JsProof.Test262.IntrinsicVerify.Read.next
#print axioms JsProof.Test262.IntrinsicVerify.Read.selection
#print axioms JsProof.Test262.IntrinsicVerify.Read.fields
#print axioms JsProof.Test262.IntrinsicVerify.Program.check
#print axioms JsProof.Test262.IntrinsicVerify.Program.site
#print axioms JsProof.Test262.IntrinsicVerify.Target.info
#print axioms JsProof.Test262.IntrinsicVerify.Tag.answer
#print axioms JsProof.Test262.IntrinsicVerify.siteAt
#print axioms JsProof.Test262.IntrinsicVerify.Prepared
#print axioms JsProof.Test262.IntrinsicVerify.Observed
#print axioms JsProof.Test262.IntrinsicVerify.ProbedAt
#print axioms JsProof.Test262.IntrinsicVerify.Program.Success
#print axioms JsProof.Test262.IntrinsicVerify.Program.Executes
#print axioms JsProof.Test262.IntrinsicVerify.Pass
#print axioms JsProof.Test262.IntrinsicVerify.method_known
#print axioms JsProof.Test262.IntrinsicVerify.same_site
#print axioms JsProof.Test262.IntrinsicVerify.approved_iff
#print axioms JsProof.Test262.IntrinsicVerify.Prepared.read
#print axioms JsProof.Test262.IntrinsicVerify.Tagged.type
#print axioms JsProof.Test262.IntrinsicVerify.Tagged.distinct
#print axioms JsProof.Test262.IntrinsicVerify.not_constructible
#print axioms JsProof.Test262.IntrinsicVerify.reject_attempts
#print axioms JsProof.Test262.IntrinsicVerify.Prepared.previous
#print axioms JsProof.Test262.IntrinsicVerify.Prepared.additional
#print axioms JsProof.Test262.IntrinsicVerify.Prepared.expected
#print axioms JsProof.Test262.IntrinsicVerify.Prepared.observed
#print axioms JsProof.Test262.IntrinsicVerify.fixed_write
#print axioms JsProof.Test262.IntrinsicVerify.different
#print axioms JsProof.Test262.IntrinsicVerify.probe
#print axioms JsProof.Test262.IntrinsicVerify.ProbedAt.finished
#print axioms JsProof.Test262.IntrinsicVerify.ProbedAt.deterministic
#print axioms JsProof.Test262.IntrinsicVerify.Approved.executes
#print axioms JsProof.Test262.IntrinsicVerify.check_iff
#print axioms JsProof.Test262.IntrinsicVerify.pass
#print axioms JsProof.Test262.IntrinsicVerify.separated
#print axioms JsProof.Test262.IntrinsicVerify.cohesive
#print axioms JsProof.Test262.IntrinsicVerify.Tag.tagged
#print axioms JsProof.Test262.IntrinsicVerify.primary_present
#print axioms JsProof.Test262.IntrinsicVerify.placement
#print axioms JsProof.Test262.IntrinsicVerify.entry_present
#print axioms JsProof.Test262.IntrinsicVerify.resolved
#print axioms JsProof.Test262.IntrinsicVerify.Approved.realized
#print axioms JsProof.Test262.IntrinsicVerify.Program.Success.realized

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyPrimordialProperty(Date,'now',{value: Date.now,writable:true,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date.now,'length',{value: 0,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');assert.sameValue(Date.now.name,'now');verifyProperty(Date.now,'name',{writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Map.prototype,'object');verifyProperty(Map,'prototype',{writable:false,enumerable:false,configurable:false});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Function.prototype[Symbol.hasInstance],'function');verifyProperty(Function.prototype,Symbol.hasInstance,{writable:false,enumerable:false,configurable:false});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.iterator,'symbol');verifyProperty(Symbol,'iterator',{writable:false,enumerable:false,configurable:false});" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Reflect,'object');assert.throws(TypeError,function(){Reflect();});assert.throws(TypeError,function(){new Reflect();});verifyProperty(this,'Reflect',{writable:true,enumerable:false,configurable:true});" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date.now,'length',{value: -0,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');assert.sameValue(Date.now.name,'parse');verifyProperty(Date.now,'name',{writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');assert.sameValue(typeof Date.now,'object');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{value: null,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date,'function');assert.throws(TypeError,function(){Date();});assert.throws(TypeError,function(){new Date();});verifyProperty(this,'Date',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.iterator,'function');verifyProperty(Symbol,'iterator',{writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date, 'now', {writable:true enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});(" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:,configurable:true});" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'parse',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{'writable':true,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{value:Date.parse,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{value:Date.now,value:Date.now,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');checkProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true},{restore:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{get: Date.now,writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof String.prototype[Symbol.iterator],'function');verifyProperty(String.prototype,'iterator',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.iterator,'symbol');verifyProperty(Symbol,Symbol.iterator,{writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.dispose,'symbol');verifyProperty(Symbol,'dispose',{writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');assert.throws(TypeError,function(){Math();});assert.throws(TypeError,function(){new Math();});verifyProperty(Date,'now',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof ArrayBuffer,'function');verifyProperty(globalThis,'ArrayBuffer',{writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');verifyProperty(Date.now,'length',{value: 0.25,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

end Tests
end JsProof.Test262.IntrinsicVerify

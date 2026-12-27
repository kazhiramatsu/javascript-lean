import Test262IntrinsicIntegrityWitness
import Test262Reflexivity

/-!
Synthetic Script regressions. Check early exit, primitive answers and binding identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IntrinsicIntegrity.lexAll
#print axioms JsProof.Test262.IntrinsicIntegrity.Read.subject
#print axioms JsProof.Test262.IntrinsicIntegrity.Read.query
#print axioms JsProof.Test262.IntrinsicIntegrity.Read.truth
#print axioms JsProof.Test262.IntrinsicIntegrity.parse
#print axioms JsProof.Test262.IntrinsicIntegrity.Program.check
#print axioms JsProof.Test262.IntrinsicIntegrity.API.answer
#print axioms JsProof.Test262.IntrinsicIntegrity.API.exec
#print axioms JsProof.Test262.IntrinsicIntegrity.Program.Executes
#print axioms JsProof.Test262.IntrinsicIntegrity.Declared
#print axioms JsProof.Test262.IntrinsicIntegrity.Resolved
#print axioms JsProof.Test262.IntrinsicIntegrity.Ran
#print axioms JsProof.Test262.IntrinsicIntegrity.root
#print axioms JsProof.Test262.IntrinsicIntegrity.scope
#print axioms JsProof.Test262.IntrinsicIntegrity.exampleHeap
#print axioms JsProof.Test262.IntrinsicIntegrity.stop
#print axioms JsProof.Test262.IntrinsicIntegrity.no_traversal
#print axioms JsProof.Test262.IntrinsicIntegrity.no_traversal_unique
#print axioms JsProof.Test262.IntrinsicIntegrity.primitive
#print axioms JsProof.Test262.IntrinsicIntegrity.symbol
#print axioms JsProof.Test262.IntrinsicIntegrity.Open.extensible
#print axioms JsProof.Test262.IntrinsicIntegrity.Open.executed
#print axioms JsProof.Test262.IntrinsicIntegrity.Resolved.executed
#print axioms JsProof.Test262.IntrinsicIntegrity.inherited
#print axioms JsProof.Test262.IntrinsicIntegrity.still_open
#print axioms JsProof.Test262.IntrinsicIntegrity.alias_global
#print axioms JsProof.Test262.IntrinsicIntegrity.executes
#print axioms JsProof.Test262.IntrinsicIntegrity.check_iff
#print axioms JsProof.Test262.IntrinsicIntegrity.pass
#print axioms JsProof.Test262.IntrinsicIntegrity.root_open
#print axioms JsProof.Test262.IntrinsicIntegrity.example_vars
#print axioms JsProof.Test262.IntrinsicIntegrity.example_root
#print axioms JsProof.Test262.IntrinsicIntegrity.inhabited
#print axioms JsProof.Test262.IntrinsicIntegrity.Program.Success.realized

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "assert(Object.isExtensible(Object.prototype));" = true := by kernel_rfl
example : accepts "var g=this;assert(!Object.isFrozen(g));" = true := by kernel_rfl
example : accepts "var result=Object.isSealed(Function.constructor);assert.sameValue(result,false);" = true := by kernel_rfl
example : accepts "var result=Object.isSealed(Array.prototype);assert.sameValue(result,false);" = true := by kernel_rfl
example : accepts "assert(Object.isSealed(null));" = true := by kernel_rfl
example : accepts "assert(!Object.isExtensible(undefined));" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.isFrozen(-0),true);" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.isExtensible(''),false);" = true := by kernel_rfl
example : accepts "var v=Object.isExtensible(Atomics);assert.sameValue(v,true);" = true := by kernel_rfl
example : accepts "assert(Object.isExtensible(globalThis));" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var target=this;assert(Object.isFrozen(target));" = false := by kernel_rfl
example : accepts "assert(!Object.isExtensible(Function.constructor));" = false := by kernel_rfl
example : accepts "var x=Object.isSealed(Math);assert.sameValue(x,true);" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.isSealed(0),false);" = false := by kernel_rfl
example : accepts "assert(Object.isExtensible(true));" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var a=Object.isSealed(Math);assert.sameValue(a,true;" = false := by kernel_rfl
example : accepts "assert(!Object.isFrozen(Array,)); ; }" = false := by kernel_rfl
example : accepts "var this=Object.isExtensible(Math);assert.sameValue(this,true);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var o={};assert(Object.isExtensible(o));" = false := by kernel_rfl
example : accepts "var Object=this;assert(Object.isExtensible(Object));" = false := by kernel_rfl
example : accepts "var x=this;assert(Object.isExtensible(this));" = false := by kernel_rfl
example : accepts "assert(!Object.isExtensible(Object.preventExtensions(Math)));" = false := by kernel_rfl
example : accepts "assert(!Object.isExtensible(Proxy.prototype));" = false := by kernel_rfl
example : accepts "var t=Object.isFrozen(Object);assert.sameValue(x,false);" = false := by kernel_rfl
example : accepts "assert(!Object.isSealed(Object));unseen();" = false := by kernel_rfl
example : accepts "assert(Object.isExtensible(this))" = false := by kernel_rfl
example : accepts "assert(Object.isExtensible(HostDefined));" = false := by kernel_rfl
example : accepts "assert(Object.isExtensible(Object.create(null)));" = false := by kernel_rfl
example : accepts "var assert=this;assert(Object.isExtensible(assert));" = false := by kernel_rfl

end Tests
end JsProof.Test262.IntrinsicIntegrity

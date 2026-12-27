import Test262IntrinsicTypeWitness
import Test262Reflexivity

/-!
Synthetic Script regressions. Check callable objects, method metadata, argument identity and exact alias use.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IntrinsicType.lexAll
#print axioms JsProof.Test262.IntrinsicType.parse
#print axioms JsProof.Test262.IntrinsicType.Read.claim
#print axioms JsProof.Test262.IntrinsicType.Read.expr
#print axioms JsProof.Test262.IntrinsicType.Read.nonNaN
#print axioms JsProof.Test262.IntrinsicType.Read.path
#print axioms JsProof.Test262.IntrinsicType.Program.check
#print axioms JsProof.Test262.IntrinsicType.lookup
#print axioms JsProof.Test262.IntrinsicType.methodShape
#print axioms JsProof.Test262.IntrinsicType.Path.words
#print axioms JsProof.Test262.IntrinsicType.typeOf
#print axioms JsProof.Test262.IntrinsicType.Operand
#print axioms JsProof.Test262.IntrinsicType.Resolves
#print axioms JsProof.Test262.IntrinsicType.Live
#print axioms JsProof.Test262.IntrinsicType.Observed
#print axioms JsProof.Test262.IntrinsicType.Ran
#print axioms JsProof.Test262.IntrinsicType.Program.Success
#print axioms JsProof.Test262.IntrinsicType.Program.Executes
#print axioms JsProof.Test262.IntrinsicType.Pass
#print axioms JsProof.Test262.IntrinsicType.method_known
#print axioms JsProof.Test262.IntrinsicType.same_site
#print axioms JsProof.Test262.IntrinsicType.Live.after
#print axioms JsProof.Test262.IntrinsicType.Live.observed
#print axioms JsProof.Test262.IntrinsicType.not_nan
#print axioms JsProof.Test262.IntrinsicType.Live.not_nan
#print axioms JsProof.Test262.IntrinsicType.Approved.direct
#print axioms JsProof.Test262.IntrinsicType.Approved.executes
#print axioms JsProof.Test262.IntrinsicType.check_iff
#print axioms JsProof.Test262.IntrinsicType.pass
#print axioms JsProof.Test262.IntrinsicType.example_vars
#print axioms JsProof.Test262.IntrinsicType.example_live
#print axioms JsProof.Test262.IntrinsicType.example_root
#print axioms JsProof.Test262.IntrinsicType.example_path
#print axioms JsProof.Test262.IntrinsicType.Program.Success.realized

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "assert.sameValue(typeof Object,'function');" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Object.prototype,'object');" = true := by kernel_rfl
example : accepts "var cache=Object.defineProperties; assert.sameValue(typeof(cache),'function');" = true := by kernel_rfl
example : accepts "assert.sameValue(Object.defineProperty.length,3);" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Math.PI,'number'); assert.notSameValue(Math.PI,NaN,'repeat');" = true := by kernel_rfl
example : accepts "var p=Math.E;assert.sameValue(typeof p,'number');assert.notSameValue(p,NaN);" = true := by kernel_rfl
example : accepts "assert.sameValue(Function.prototype.length,0);" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Function.prototype,'function');" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.hasInstance,'symbol');" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Iterator,'function');" = true := by kernel_rfl
example : accepts "var cache = Date.prototype.toISOString; assert.sameValue(cache.length,0);" = true := by kernel_rfl
example : accepts "assert.sameValue(typeof Map.prototype,'object');" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "assert.sameValue(Date.now.length,-0);" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Function.prototype,'object');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Object.prototype,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(Object.defineProperties.length,3);" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.matchAll,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Math.LOG2E,'object');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Math.PI,'number');assert.notSameValue(NaN,NaN);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var f=Array.prototype.every assert.sameValue(typeof f,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Object.,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now, 'function');(" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var assert = Object; assert.sameValue(typeof assert,'function');" = false := by kernel_rfl
example : accepts "var undefined = Object; assert.sameValue(typeof undefined,'function');" = false := by kernel_rfl
example : accepts "var Object = Object; assert.sameValue(typeof Object,'function');" = false := by kernel_rfl
example : accepts "var constructor = Map; assert.sameValue(typeof constructor,'function');" = false := by kernel_rfl
example : accepts "var f = Date.now; assert.sameValue(typeof Math.max,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Math.PI,'number');assert.notSameValue(Math.LN2,NaN);" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Object,'function');assert.notSameValue(Object,NaN);" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Proxy.prototype,'undefined');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof notHere,'undefined');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Iterator.prototype.constructor,'function');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Symbol.dispose,'symbol');" = false := by kernel_rfl
example : accepts "assert.sameValue(typeof Date.now,'function');throw 1;" = false := by kernel_rfl

end Tests
end JsProof.Test262.IntrinsicType

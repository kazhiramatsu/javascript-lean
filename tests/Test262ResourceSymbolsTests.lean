import Test262Reflexivity
import Test262ResourceSymbols

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceSymbols.Controls

def accepts (host helper : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any (verify host helper)
  | .error _ => false

theorem no_key : accepts false false
    "assert.sameValue(Symbol.keyFor(Symbol.asyncDispose),undefined);" = true := by kernel_rfl

theorem alias : accepts true false
    "var OSymbol=$262.createRealm().global.Symbol; assert.sameValue(Symbol.dispose, OSymbol.dispose);" = true := by kernel_rfl

theorem different : accepts true false
    "var OSymbol=$262.createRealm().global.Symbol; assert.sameValue(Symbol.asyncDispose, OSymbol.dispose);" = false := by kernel_rfl

theorem unavailable : accepts false false
    "var OSymbol=$262.createRealm().global.Symbol; assert.sameValue(Symbol.asyncDispose, OSymbol.asyncDispose);" = false := by kernel_rfl

theorem descriptor_test : accepts false true
    "assert.sameValue(typeof Symbol.dispose, 'symbol');verifyProperty(Symbol, 'dispose', {writable:false,configurable:false,enumerable:false});" = true := by kernel_rfl

theorem wrong_attribute : accepts false true
    "assert.sameValue(typeof Symbol.dispose, 'symbol');verifyProperty(Symbol, 'dispose', {writable:false,configurable:true,enumerable:false});" = false := by kernel_rfl

theorem missing : accepts false true
    "assert.sameValue(typeof Symbol.dispose, 'symbol');verifyProperty(Symbol, 'dispose', {writable:false,enumerable:false});" = false := by kernel_rfl

theorem not_resource : accepts false false
    "assert.sameValue(Symbol.keyFor(Symbol.iterator),undefined);" = false := by kernel_rfl

end JsProof.Test262.ResourceSymbols.Controls

#print axioms JsProof.Test262.ResourceSymbols.distinct
#print axioms JsProof.Test262.ResourceSymbols.disjoint
#print axioms JsProof.Test262.ResourceSymbols.registry_miss
#print axioms JsProof.Test262.ResourceSymbols.earlier
#print axioms JsProof.Test262.ResourceSymbols.interned
#print axioms JsProof.Test262.ResourceSymbols.imported
#print axioms JsProof.Test262.ResourceSymbols.local_member
#print axioms JsProof.Test262.ResourceSymbols.realm_pair
#print axioms JsProof.Test262.ResourceSymbols.shared_iff
#print axioms JsProof.Test262.ResourceSymbols.locked
#print axioms JsProof.Test262.ResourceSymbols.effect
#print axioms JsProof.Test262.ResourceSymbols.verified
#print axioms JsProof.Test262.ResourceSymbols.proved
#print axioms JsProof.Test262.ResourceSymbols.pass
#print axioms JsProof.Test262.ResourceSymbols.Controls.no_key
#print axioms JsProof.Test262.ResourceSymbols.Controls.alias
#print axioms JsProof.Test262.ResourceSymbols.Controls.different
#print axioms JsProof.Test262.ResourceSymbols.Controls.unavailable
#print axioms JsProof.Test262.ResourceSymbols.Controls.descriptor_test
#print axioms JsProof.Test262.ResourceSymbols.Controls.wrong_attribute
#print axioms JsProof.Test262.ResourceSymbols.Controls.missing
#print axioms JsProof.Test262.ResourceSymbols.Controls.not_resource

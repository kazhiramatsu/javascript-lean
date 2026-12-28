import Test262Reflexivity
import Test262AtomicsMetadata

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AtomicsMetadata.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem binding : accepts
    "verifyProperty(Atomics, 'pause', {enumerable: false, writable: true, configurable: true});" = true := by kernel_rfl

theorem arity : accepts
    "verifyProperty(Atomics.pause, 'length', {value: 0, enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem wrongArity : accepts
    "verifyProperty(Atomics.pause, 'length', {value: 1, enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem write : accepts
    "verifyProperty(Atomics, 'pause', {enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem wrongName : accepts
    "verifyProperty(Atomics.pause, 'name', {value: 'wait', enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem unrelated : accepts
    "verifyProperty(Math.sumPrecise, 'name', {value: 'sumPrecise', enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

end JsProof.Test262.AtomicsMetadata.Controls

#print axioms JsProof.Test262.AtomicsMetadata.pass
#print axioms JsProof.Test262.AtomicsMetadata.Controls.binding
#print axioms JsProof.Test262.AtomicsMetadata.Controls.arity
#print axioms JsProof.Test262.AtomicsMetadata.Controls.wrongArity
#print axioms JsProof.Test262.AtomicsMetadata.Controls.write
#print axioms JsProof.Test262.AtomicsMetadata.Controls.wrongName
#print axioms JsProof.Test262.AtomicsMetadata.Controls.unrelated

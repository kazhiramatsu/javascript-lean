import Test262Reflexivity
import Test262EditionMetadata

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EditionMetadata.Controls

def accepts (src : String) : Bool :=
  match lexAll src with
  | .ok tokens => (parse tokens).any check
  | .error _ => false

theorem staticInput : accepts
    "verifyProperty(Uint8Array.fromBase64, 'length', {value: 1, enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem viewOutput : accepts
    "verifyProperty(Uint8Array.prototype.toBase64, 'length', {value: 0, enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem viewInput : accepts
    "verifyProperty(Uint8Array.prototype, 'setFromHex', {enumerable: false, writable: true, configurable: true});" = true := by kernel_rfl

theorem errorType : accepts
    "verifyProperty(Error, 'isError', {enumerable: false, writable: true, configurable: true});" = true := by kernel_rfl

theorem json : accepts
    "verifyProperty(JSON.rawJSON, 'length', {value: 1, enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem math : accepts
    "verifyProperty(Math.sumPrecise, 'name', {value: 'sumPrecise', enumerable: false, writable: false, configurable: true});" = true := by kernel_rfl

theorem optional : accepts
    "verifyProperty(Uint8Array.prototype.toBase64, 'length', {value: 1, enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem misplaced : accepts
    "verifyProperty(Uint8Array, 'setFromBase64', {enumerable: false, writable: true, configurable: true});" = false := by kernel_rfl

theorem wrongView : accepts
    "verifyProperty(Int8Array, 'fromHex', {enumerable: false, writable: true, configurable: true});" = false := by kernel_rfl

theorem draft : accepts
    "verifyProperty(Atomics.pause, 'length', {value: 0, enumerable: false, writable: false, configurable: true});" = false := by kernel_rfl

theorem extra : accepts
    "verifyProperty(JSON.rawJSON, 'length', {value: 1, enumerable: false, writable: false, configurable: true}); JSON.rawJSON(0);" = false := by kernel_rfl

end JsProof.Test262.EditionMetadata.Controls

#print axioms JsProof.Test262.EditionMetadata.pass
#print axioms JsProof.Test262.EditionMetadata.Controls.staticInput
#print axioms JsProof.Test262.EditionMetadata.Controls.viewOutput
#print axioms JsProof.Test262.EditionMetadata.Controls.viewInput
#print axioms JsProof.Test262.EditionMetadata.Controls.errorType
#print axioms JsProof.Test262.EditionMetadata.Controls.json
#print axioms JsProof.Test262.EditionMetadata.Controls.math
#print axioms JsProof.Test262.EditionMetadata.Controls.optional
#print axioms JsProof.Test262.EditionMetadata.Controls.misplaced
#print axioms JsProof.Test262.EditionMetadata.Controls.wrongView
#print axioms JsProof.Test262.EditionMetadata.Controls.draft
#print axioms JsProof.Test262.EditionMetadata.Controls.extra

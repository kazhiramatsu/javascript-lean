import Test262SmTypedPoisonBuffer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedPoisonBuffer.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨1024,[]⟩ = true := by kernel_rfl

example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(5);Object.defineProperty(testArray,\"buffer\",{get(){throw new Error(\"boom\");}});testArray.sort();}" = some true := by kernel_rfl
example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(1025);Object.defineProperty(testArray,\"buffer\",{get(){throw new Error(\"boom\");}});testArray.sort();}" = some false := by kernel_rfl
example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(5);Object.defineProperty(testArray,\"length\",{get(){throw new Error(\"boom\");}});testArray.sort();}" = none := by kernel_rfl
example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(5);Object.defineProperty(testArray,\"buffer\",{get(){return new Error(\"boom\");}});testArray.sort();}" = none := by kernel_rfl
example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(5);Object.defineProperty(testArray,\"buffer\",{get(){throw\nnew Error(\"boom\");}});testArray.sort();}" = none := by kernel_rfl
example : inspect "for(var ctor of anyTypedArrayConstructors){var testArray=new ctor(5);Object.defineProperty(testArray,\"buffer\",{get(){throw new Error(\"boom\");}});testArray.sort(() => 0);}" = none := by kernel_rfl

end JsProof.Test262.SmTypedPoisonBuffer.Tests

#print axioms JsProof.Test262.SmTypedPoisonBuffer.slot
#print axioms JsProof.Test262.SmTypedPoisonBuffer.typed
#print axioms JsProof.Test262.SmTypedPoisonBuffer.holder
#print axioms JsProof.Test262.SmTypedPoisonBuffer.getter
#print axioms JsProof.Test262.SmTypedPoisonBuffer.locked
#print axioms JsProof.Test262.SmTypedPoisonBuffer.fields
#print axioms JsProof.Test262.SmTypedPoisonBuffer.realm
#print axioms JsProof.Test262.SmTypedPoisonBuffer.before
#print axioms JsProof.Test262.SmTypedPoisonBuffer.installed
#print axioms JsProof.Test262.SmTypedPoisonBuffer.trap
#print axioms JsProof.Test262.SmTypedPoisonBuffer.hooks
#print axioms JsProof.Test262.SmTypedPoisonBuffer.requested
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Installed
#print axioms JsProof.Test262.SmTypedPoisonBuffer.defined
#print axioms JsProof.Test262.SmTypedPoisonBuffer.wrong_key
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Preserves
#print axioms JsProof.Test262.SmTypedPoisonBuffer.protected_writes
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Complete
#print axioms JsProof.Test262.SmTypedPoisonBuffer.held
#print axioms JsProof.Test262.SmTypedPoisonBuffer.protected_get
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Built
#print axioms JsProof.Test262.SmTypedPoisonBuffer.construct
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Row
#print axioms JsProof.Test262.SmTypedPoisonBuffer.row
#print axioms JsProof.Test262.SmTypedPoisonBuffer.lex
#print axioms JsProof.Test262.SmTypedPoisonBuffer.scheme
#print axioms JsProof.Test262.SmTypedPoisonBuffer.piece
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Program
#print axioms JsProof.Test262.SmTypedPoisonBuffer.parse
#print axioms JsProof.Test262.SmTypedPoisonBuffer.approved
#print axioms JsProof.Test262.SmTypedPoisonBuffer.last
#print axioms JsProof.Test262.SmTypedPoisonBuffer.step
#print axioms JsProof.Test262.SmTypedPoisonBuffer.sequence
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Runs
#print axioms JsProof.Test262.SmTypedPoisonBuffer.approved_iff
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Runs.finalReceiver
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Pass
#print axioms JsProof.Test262.SmTypedPoisonBuffer.verified
#print axioms JsProof.Test262.SmTypedPoisonBuffer.Pass.replay

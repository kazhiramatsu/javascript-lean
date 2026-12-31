import Test262SmTypedBridge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedBridge.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : owner ≠ expected := fun h => by cases h
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new g2.Int32Array([9,0,9])),new Int32Array([0,9,9]));" = some true := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new g2.Int32Array([10,2])),new Int32Array([2,10]));" = some true := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new g2.Int32Array([1,3])),new Int32Array([3,1]));" = some false := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new g2.Int32Array([1,3])),new Int32Array([1]));" = some false := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new Int32Array([9,0,9])),new Int32Array([0,9,9]));" = none := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.apply(new g2.Int32Array([9,0,9])),new Int32Array([0,9,9]));" = none := by kernel_rfl
example : inspect "let g2=$262.createRealm().global;assert.compareArray(Int32Array.prototype.sort.call(new g2.Int32Array([9,0,9])),new g2.Int32Array([0,9,9]));" = none := by kernel_rfl

end JsProof.Test262.SmTypedBridge.Tests

#print axioms JsProof.Test262.SmTypedBridge.w
#print axioms JsProof.Test262.SmTypedBridge.k
#print axioms JsProof.Test262.SmTypedBridge.built
#print axioms JsProof.Test262.SmTypedBridge.Exact
#print axioms JsProof.Test262.SmTypedBridge.exactColumn
#print axioms JsProof.Test262.SmTypedBridge.exact_iff
#print axioms JsProof.Test262.SmTypedBridge.populate
#print axioms JsProof.Test262.SmTypedBridge.Reads
#print axioms JsProof.Test262.SmTypedBridge.read_all
#print axioms JsProof.Test262.SmTypedBridge.Matched
#print axioms JsProof.Test262.SmTypedBridge.matched
#print axioms JsProof.Test262.SmTypedBridge.canonical_result
#print axioms JsProof.Test262.SmTypedBridge.compared_after_any_sort
#print axioms JsProof.Test262.SmTypedBridge.owner
#print axioms JsProof.Test262.SmTypedBridge.expected
#print axioms JsProof.Test262.SmTypedBridge.methodId
#print axioms JsProof.Test262.SmTypedBridge.callSite
#print axioms JsProof.Test262.SmTypedBridge.callable
#print axioms JsProof.Test262.SmTypedBridge.Preserved
#print axioms JsProof.Test262.SmTypedBridge.Entered
#print axioms JsProof.Test262.SmTypedBridge.entered
#print axioms JsProof.Test262.SmTypedBridge.any_schedule
#print axioms JsProof.Test262.SmTypedBridge.lex
#print axioms JsProof.Test262.SmTypedBridge.piece
#print axioms JsProof.Test262.SmTypedBridge.scheme
#print axioms JsProof.Test262.SmTypedBridge.Program
#print axioms JsProof.Test262.SmTypedBridge.literals
#print axioms JsProof.Test262.SmTypedBridge.parse
#print axioms JsProof.Test262.SmTypedBridge.approved
#print axioms JsProof.Test262.SmTypedBridge.Runs
#print axioms JsProof.Test262.SmTypedBridge.approved_iff
#print axioms JsProof.Test262.SmTypedBridge.Pass
#print axioms JsProof.Test262.SmTypedBridge.verified
#print axioms JsProof.Test262.SmTypedBridge.Pass.replay

import Test262SmTypedBuffer
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedBuffer.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

open Objects
open TypedArrays.Region (Fault)
def failed (size : Nat) (offset count : TypedCtorBuffer.Argument) (expected : Fault) :=
  let slot := Slot.mk "pool" size
  let arg := TypedCtorBuffer.Call.mk offset count
  match TypedArrays.Region.run (arg.input .int32 slot.back) TypedArrayStates.targetId slot.live with
  | (.error e,_) => decide (e = expected)
  | _ => false
example : failed 16 (.number (.ofInt (-1))) .missing (.offset .rangeError) = true := by kernel_rfl
example : failed 12 (.number (.ofNat 1)) (.number (.ofInt (-1))) .misaligned = true := by kernel_rfl
example : failed 15 .missing .missing .remainder = true := by kernel_rfl
example : failed 16 (.number (.ofNat 20)) .undef .offsetRange = true := by kernel_rfl
example : failed 16 (.number (.ofNat 12)) (.number (.ofNat 2)) .capacity = true := by kernel_rfl
example : failed 15 (.number (.ofNat 20)) .missing .offsetRange = false := by kernel_rfl

example : inspect "var low = new ArrayBuffer(20);\nvar odd = new ArrayBuffer(19);\nassert.sameValue(new Int32Array(low).length,5);\nassert.sameValue(new Int32Array(low, undefined).length,5);\nassert.sameValue(new Int32Array(low, undefined, undefined).length,5);\nassert.sameValue(new Int32Array(low, 8, undefined).length,3);\nassert.throws(RangeError, () => new Int32Array(low, -1));\nassert.throws(RangeError, () => new Int32Array(low, 18));\nassert.throws(RangeError, () => new Int32Array(odd));\nassert.throws(RangeError, () => new Int32Array(low, 24));\nassert.throws(RangeError, () => new Int32Array(low, 8, 4));\nassert.sameValue(new Int32Array(odd, 8, 2).length,2);" = some true := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4,undefined).length,4);" = some true := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4).length,4);" = some true := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4,0).length,4);" = some false := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,1,undefined).length,4);" = some false := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(missing,4,undefined).length,4);" = some false := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(65537);assert.sameValue(new Int32Array(bank,4,undefined).length,4);" = some false := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4,undefined,undefined).length,4);" = none := by kernel_rfl
example : inspect "var RangeError=new ArrayBuffer(20);assert.sameValue(new Int32Array(RangeError,4,undefined).length,4);" = none := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4,undefined).length,4);" = none := by kernel_rfl
example : inspect "var low = new ArrayBuffer(20);\nvar odd = new ArrayBuffer(19);\nassert.sameValue(new Int32Array(low).length,5);\nassert.sameValue(new Int32Array(low, undefined).length,5);\nassert.sameValue(new Int32Array(low, undefined, undefined).length,5);\nassert.sameValue(new Int32Array(low, 8, undefined).length,3);\nassert.throws(TypeError, () => new Int32Array(low, -1));\nassert.throws(RangeError, () => new Int32Array(low, 18));\nassert.throws(RangeError, () => new Int32Array(odd));\nassert.throws(RangeError, () => new Int32Array(low, 24));\nassert.throws(RangeError, () => new Int32Array(low, 8, 4));\nassert.sameValue(new Int32Array(odd, 8, 2).length,2);" = none := by kernel_rfl
example : inspect "var low = new ArrayBuffer(20);\nvar odd = new ArrayBuffer(19);\nassert.sameValue(new Int32Array(low).length,5);\nassert.sameValue(new Int32Array(low, undefined).length,5);\nassert.sameValue(new Int32Array(low, undefined, undefined).length,5);\nassert.sameValue(new Int32Array(low, 8, undefined).length,3);\nassert.throws(RangeError, ()\n=> new Int32Array(low, -1));\nassert.throws(RangeError, () => new Int32Array(low, 18));\nassert.throws(RangeError, () => new Int32Array(odd));\nassert.throws(RangeError, () => new Int32Array(low, 24));\nassert.throws(RangeError, () => new Int32Array(low, 8, 4));\nassert.sameValue(new Int32Array(odd, 8, 2).length,2);" = none := by kernel_rfl
example : inspect "var bank=new ArrayBuffer(20);assert.sameValue(new Int32Array(bank,4,undefined).length,4); return;" = none := by kernel_rfl

end JsProof.Test262.SmTypedBuffer.Tests

#print axioms JsProof.Test262.SmTypedBuffer.lex
#print axioms JsProof.Test262.SmTypedBuffer.piece
#print axioms JsProof.Test262.SmTypedBuffer.scheme
#print axioms JsProof.Test262.SmTypedBuffer.Slot
#print axioms JsProof.Test262.SmTypedBuffer.Bank
#print axioms JsProof.Test262.SmTypedBuffer.Bank.resolve
#print axioms JsProof.Test262.SmTypedBuffer.Claimant
#print axioms JsProof.Test262.SmTypedBuffer.Claimant.claim
#print axioms JsProof.Test262.SmTypedBuffer.Step
#print axioms JsProof.Test262.SmTypedBuffer.Program
#print axioms JsProof.Test262.SmTypedBuffer.binding
#print axioms JsProof.Test262.SmTypedBuffer.argument
#print axioms JsProof.Test262.SmTypedBuffer.optional
#print axioms JsProof.Test262.SmTypedBuffer.constructorCall
#print axioms JsProof.Test262.SmTypedBuffer.step
#print axioms JsProof.Test262.SmTypedBuffer.steps
#print axioms JsProof.Test262.SmTypedBuffer.parse
#print axioms JsProof.Test262.SmTypedBuffer.Slot.back
#print axioms JsProof.Test262.SmTypedBuffer.Slot.live
#print axioms JsProof.Test262.SmTypedBuffer.Slot.small
#print axioms JsProof.Test262.SmTypedBuffer.Created
#print axioms JsProof.Test262.SmTypedBuffer.created_iff
#print axioms JsProof.Test262.SmTypedBuffer.Bank.safe
#print axioms JsProof.Test262.SmTypedBuffer.Allocated
#print axioms JsProof.Test262.SmTypedBuffer.allocation_iff
#print axioms JsProof.Test262.SmTypedBuffer.selected
#print axioms JsProof.Test262.SmTypedBuffer.Outcome
#print axioms JsProof.Test262.SmTypedBuffer.check
#print axioms JsProof.Test262.SmTypedBuffer.One
#print axioms JsProof.Test262.SmTypedBuffer.check_iff
#print axioms JsProof.Test262.SmTypedBuffer.unique
#print axioms JsProof.Test262.SmTypedBuffer.accepts_length
#print axioms JsProof.Test262.SmTypedBuffer.rejects_range
#print axioms JsProof.Test262.SmTypedBuffer.nextHeap
#print axioms JsProof.Test262.SmTypedBuffer.receipt
#print axioms JsProof.Test262.SmTypedBuffer.recorded
#print axioms JsProof.Test262.SmTypedBuffer.Checks
#print axioms JsProof.Test262.SmTypedBuffer.go
#print axioms JsProof.Test262.SmTypedBuffer.Checks.proof
#print axioms JsProof.Test262.SmTypedBuffer.verifiedChecks
#print axioms JsProof.Test262.SmTypedBuffer.errors
#print axioms JsProof.Test262.SmTypedBuffer.Checks.count
#print axioms JsProof.Test262.SmTypedBuffer.approved
#print axioms JsProof.Test262.SmTypedBuffer.Runs
#print axioms JsProof.Test262.SmTypedBuffer.approved_iff
#print axioms JsProof.Test262.SmTypedBuffer.Pass
#print axioms JsProof.Test262.SmTypedBuffer.verified
#print axioms JsProof.Test262.SmTypedBuffer.Pass.replay

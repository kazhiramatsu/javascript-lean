import Test262SmTypedEmpty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedEmpty.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨none,none⟩ = true := by kernel_rfl
example : approved ⟨some 4097,none⟩ = false := by kernel_rfl
example : approved ⟨none,some 65537⟩ = false := by kernel_rfl
example : JsProof.Objects.TypedArrays.Copy.plan (source .int16 0) .int16 = .cloned 0 := by kernel_rfl
example : JsProof.Objects.TypedArrays.Copy.plan (gone .int16 0) .int16 = .invalid := by kernel_rfl
example : (JsProof.Objects.Buffers.Slots.shared 0 none).detach = none := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var buf=new constructor(4);$DETACHBUFFER(buf.buffer);assert.throws(TypeError,()=>new constructor(buf));var buffer=new ArrayBuffer(17);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buffer));}" = some true := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var buf=new constructor();$DETACHBUFFER(buf.buffer);assert.throws(TypeError,()=>new constructor(buf));var buffer=new ArrayBuffer(10);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buffer));}" = some true := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var buf=new constructor(4);$DETACHBUFFER(buf);assert.throws(TypeError,()=>new constructor(buf));var buffer=new ArrayBuffer(17);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buffer));}" = none := by kernel_rfl
example : inspect "for(var constructor of sharedTypedArrayConstructors){var buf=new constructor(4);$DETACHBUFFER(buf.buffer);assert.throws(TypeError,()=>new constructor(buf));var buffer=new ArrayBuffer(17);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buffer));}" = none := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var buf=new constructor(4);$DETACHBUFFER(buf.buffer);assert.throws(TypeError,()=>new constructor(buf));var buffer=new ArrayBuffer(17);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buf));}" = none := by kernel_rfl
example : inspect "for(var constructor of typedArrayConstructors){var buf=new constructor(4);$DETACHBUFFER(buf.buffer);assert.throws(RangeError,()=>new constructor(buf));var buffer=new ArrayBuffer(17);$DETACHBUFFER(buffer);assert.throws(TypeError,()=>new constructor(buffer));}" = none := by kernel_rfl

end JsProof.Test262.SmTypedEmpty.Tests

#print axioms JsProof.Test262.SmTypedEmpty.Count
#print axioms JsProof.Test262.SmTypedEmpty.size
#print axioms JsProof.Test262.SmTypedEmpty.Init
#print axioms JsProof.Test262.SmTypedEmpty.init
#print axioms JsProof.Test262.SmTypedEmpty.capacity
#print axioms JsProof.Test262.SmTypedEmpty.block
#print axioms JsProof.Test262.SmTypedEmpty.Transfer
#print axioms JsProof.Test262.SmTypedEmpty.moved
#print axioms JsProof.Test262.SmTypedEmpty.captured
#print axioms JsProof.Test262.SmTypedEmpty.source
#print axioms JsProof.Test262.SmTypedEmpty.gone
#print axioms JsProof.Test262.SmTypedEmpty.Donor
#print axioms JsProof.Test262.SmTypedEmpty.donor
#print axioms JsProof.Test262.SmTypedEmpty.HeapSlots
#print axioms JsProof.Test262.SmTypedEmpty.raw
#print axioms JsProof.Test262.SmTypedEmpty.stage
#print axioms JsProof.Test262.SmTypedEmpty.input
#print axioms JsProof.Test262.SmTypedEmpty.expected
#print axioms JsProof.Test262.SmTypedEmpty.empty
#print axioms JsProof.Test262.SmTypedEmpty.usable
#print axioms JsProof.Test262.SmTypedEmpty.prepared
#print axioms JsProof.Test262.SmTypedEmpty.prepared_of_small
#print axioms JsProof.Test262.SmTypedEmpty.Other
#print axioms JsProof.Test262.SmTypedEmpty.other
#print axioms JsProof.Test262.SmTypedEmpty.Other.only
#print axioms JsProof.Test262.SmTypedEmpty.lex
#print axioms JsProof.Test262.SmTypedEmpty.Program
#print axioms JsProof.Test262.SmTypedEmpty.given
#print axioms JsProof.Test262.SmTypedEmpty.transfer
#print axioms JsProof.Test262.SmTypedEmpty.parse
#print axioms JsProof.Test262.SmTypedEmpty.approved
#print axioms JsProof.Test262.SmTypedEmpty.exactly
#print axioms JsProof.Test262.SmTypedEmpty.Runs
#print axioms JsProof.Test262.SmTypedEmpty.approved_iff
#print axioms JsProof.Test262.SmTypedEmpty.twenty
#print axioms JsProof.Test262.SmTypedEmpty.Pass
#print axioms JsProof.Test262.SmTypedEmpty.verified
#print axioms JsProof.Test262.SmTypedEmpty.Pass.replay

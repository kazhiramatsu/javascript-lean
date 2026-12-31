import Test262SmTypedClone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedClone.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : accepts (decode [0,1,2]) = true := by kernel_rfl
example : accepts (decode [256]) = false := by kernel_rfl
example : JsProof.Objects.SpeciesConstructor.Selected (spec []) installed 0
    (.throwValue (.object installed.nodes.length),(installed.allocate (thrown [])).2) :=
  would_throw setup_exact.2.2 []

example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = some true := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([1,128]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = some false := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw\nnew Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.iterator](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr.buffer);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}" = none := by kernel_rfl
example : inspect "for(let ctor of typedArrayConstructors){let arr=new ctor([7,3,1,0,64,127,11,4]);arr.buffer.constructor={get [Symbol.species](){throw new Error('probe');}};for(let ctor2 of typedArrayConstructors){let arr2=new ctor2(arr);assert.sameValue(Object.getPrototypeOf(arr2.buffer),ArrayBuffer.prototype);assert.sameValue(arr2.buffer.constructor,ArrayBuffer);}}alert();" = none := by kernel_rfl

end JsProof.Test262.SmTypedClone.Tests

#print axioms JsProof.Test262.SmTypedClone.Payload
#print axioms JsProof.Test262.SmTypedClone.Holds
#print axioms JsProof.Test262.SmTypedClone.Exact
#print axioms JsProof.Test262.SmTypedClone.observed
#print axioms JsProof.Test262.SmTypedClone.kept
#print axioms JsProof.Test262.SmTypedClone.next
#print axioms JsProof.Test262.SmTypedClone.written
#print axioms JsProof.Test262.SmTypedClone.within
#print axioms JsProof.Test262.SmTypedClone.raw
#print axioms JsProof.Test262.SmTypedClone.Operation
#print axioms JsProof.Test262.SmTypedClone.BytesPost
#print axioms JsProof.Test262.SmTypedClone.bytes
#print axioms JsProof.Test262.SmTypedClone.cell
#print axioms JsProof.Test262.SmTypedClone.admissible
#print axioms JsProof.Test262.SmTypedClone.ValuesFit
#print axioms JsProof.Test262.SmTypedClone.cells_iff
#print axioms JsProof.Test262.SmTypedClone.ValuesFit.normalized
#print axioms JsProof.Test262.SmTypedClone.accepts
#print axioms JsProof.Test262.SmTypedClone.Accepted
#print axioms JsProof.Test262.SmTypedClone.accepts_iff
#print axioms JsProof.Test262.SmTypedClone.numeric
#print axioms JsProof.Test262.SmTypedClone.record
#print axioms JsProof.Test262.SmTypedClone.Accepted.prepared
#print axioms JsProof.Test262.SmTypedClone.reads
#print axioms JsProof.Test262.SmTypedClone.TypedPrototype
#print axioms JsProof.Test262.SmTypedClone.typed
#print axioms JsProof.Test262.SmTypedClone.Shape
#print axioms JsProof.Test262.SmTypedClone.shape
#print axioms JsProof.Test262.SmTypedClone.Preserved
#print axioms JsProof.Test262.SmTypedClone.FromCells
#print axioms JsProof.Test262.SmTypedClone.constructed
#print axioms JsProof.Test262.SmTypedClone.FromCells.contents
#print axioms JsProof.Test262.SmTypedClone.Each
#print axioms JsProof.Test262.SmTypedClone.each_iff
#print axioms JsProof.Test262.SmTypedClone.Here
#print axioms JsProof.Test262.SmTypedClone.Born
#print axioms JsProof.Test262.SmTypedClone.born
#print axioms JsProof.Test262.SmTypedClone.Once
#print axioms JsProof.Test262.SmTypedClone.Batch
#print axioms JsProof.Test262.SmTypedClone.batch
#print axioms JsProof.Test262.SmTypedClone.trap
#print axioms JsProof.Test262.SmTypedClone.setup
#print axioms JsProof.Test262.SmTypedClone.poisoned
#print axioms JsProof.Test262.SmTypedClone.installed
#print axioms JsProof.Test262.SmTypedClone.thrown
#print axioms JsProof.Test262.SmTypedClone.failIfRead
#print axioms JsProof.Test262.SmTypedClone.spec
#print axioms JsProof.Test262.SmTypedClone.Hot
#print axioms JsProof.Test262.SmTypedClone.setup_exact
#print axioms JsProof.Test262.SmTypedClone.would_throw
#print axioms JsProof.Test262.SmTypedClone.batch_hot
#print axioms JsProof.Test262.SmTypedClone.lex
#print axioms JsProof.Test262.SmTypedClone.Program
#print axioms JsProof.Test262.SmTypedClone.decode
#print axioms JsProof.Test262.SmTypedClone.Program.input
#print axioms JsProof.Test262.SmTypedClone.nativeLoop
#print axioms JsProof.Test262.SmTypedClone.bodyError
#print axioms JsProof.Test262.SmTypedClone.assertProto
#print axioms JsProof.Test262.SmTypedClone.assertBuffer
#print axioms JsProof.Test262.SmTypedClone.parse
#print axioms JsProof.Test262.SmTypedClone.approved
#print axioms JsProof.Test262.SmTypedClone.Raises
#print axioms JsProof.Test262.SmTypedClone.Iteration
#print axioms JsProof.Test262.SmTypedClone.Runs
#print axioms JsProof.Test262.SmTypedClone.approved_iff
#print axioms JsProof.Test262.SmTypedClone.pair
#print axioms JsProof.Test262.SmTypedClone.Pass
#print axioms JsProof.Test262.SmTypedClone.verified
#print axioms JsProof.Test262.SmTypedClone.Pass.replay

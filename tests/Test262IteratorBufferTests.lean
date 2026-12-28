import Test262IteratorBuffer
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Indexed.Selected.transfer
#print axioms JsProof.Objects.Iteration.Indexed.Step.transfer
#print axioms JsProof.Objects.Iteration.Indexed.next_transfer
#print axioms JsProof.Objects.Iteration.Indexed.refine_trans
#print axioms JsProof.Objects.Iteration.Indexed.collected
#print axioms JsProof.Objects.Iteration.Indexed.Collected.run
#print axioms JsProof.Objects.Iteration.Indexed.collect_iff
#print axioms JsProof.Objects.Iteration.Indexed.Collected.unique
#print axioms JsProof.Test262.IteratorBuffer.encoded
#print axioms JsProof.Test262.IteratorBuffer.fits
#print axioms JsProof.Test262.IteratorBuffer.write
#print axioms JsProof.Test262.IteratorBuffer.Stored.outside
#print axioms JsProof.Test262.IteratorBuffer.Stored.read
#print axioms JsProof.Test262.IteratorBuffer.Writes.earlier
#print axioms JsProof.Test262.IteratorBuffer.Writes.read
#print axioms JsProof.Test262.IteratorBuffer.validated
#print axioms JsProof.Test262.IteratorBuffer.length_iff
#print axioms JsProof.Test262.IteratorBuffer.valid
#print axioms JsProof.Test262.IteratorBuffer.Writes.descriptor
#print axioms JsProof.Test262.IteratorBuffer.Writes.refines
#print axioms JsProof.Test262.IteratorBuffer.commutes
#print axioms JsProof.Test262.IteratorBuffer.agrees
#print axioms JsProof.Test262.IteratorBuffer.inheritance
#print axioms JsProof.Test262.IteratorBuffer.drained
#print axioms JsProof.Test262.IteratorBuffer.initialized
#print axioms JsProof.Test262.IteratorBuffer.filled
#print axioms JsProof.Test262.IteratorBuffer.steps_iff
#print axioms JsProof.Test262.IteratorBuffer.Steps.transfer
#print axioms JsProof.Test262.IteratorBuffer.Steps.typedNext
#print axioms JsProof.Test262.IteratorBuffer.run_iff
#print axioms JsProof.Test262.IteratorBuffer.check_iff
#print axioms JsProof.Test262.IteratorBuffer.Passed.unique
#print axioms JsProof.Test262.IteratorBuffer.passBoth
#print axioms JsProof.Test262.IteratorBuffer.lexAll
#print axioms JsProof.Test262.IteratorBuffer.parse
#print axioms JsProof.Test262.IteratorBuffer.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem wrapped : accepted "var array=new Int8Array([255]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,-1);result=iterator.next();assert.sameValue(result.done,true);result=iterator.next();assert.sameValue(result.value,undefined);" = true :=
  by kernel_rfl

theorem clamped : accepted "var array=new Uint8ClampedArray([3.5]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,4);" = true :=
  by kernel_rfl

theorem nanValue : accepted "var array=new Float32Array([NaN]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,NaN);" = true :=
  by kernel_rfl

theorem bigDomain : accepted "var array=new BigUint64Array([4n]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,4n);" = true :=
  by kernel_rfl

theorem mixedDomain : accepted "var array=new BigInt64Array([4]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,4n);" = false :=
  by kernel_rfl

theorem distinctZeros : accepted "var array=new Float64Array([-0]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,0);" = false :=
  by kernel_rfl

theorem wrongCell : accepted "var array=new Uint8Array([256]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,256);" = false :=
  by kernel_rfl

theorem unknown : accepted "var array=new Uint7Array([5]);var iterator=array[Symbol.iterator]();var result;result=iterator.next();assert.sameValue(result.value,5);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorBuffer

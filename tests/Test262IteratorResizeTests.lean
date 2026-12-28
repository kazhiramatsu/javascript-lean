import Test262IteratorResize
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorResize.Image.change
#print axioms JsProof.Test262.IteratorResize.encode_ten
#print axioms JsProof.Test262.IteratorResize.small
#print axioms JsProof.Test262.IteratorResize.fill
#print axioms JsProof.Test262.IteratorResize.Fill.read
#print axioms JsProof.Test262.IteratorResize.Fill.image
#print axioms JsProof.Test262.IteratorResize.borrowed
#print axioms JsProof.Test262.IteratorResize.scaled
#print axioms JsProof.Test262.IteratorResize.fits
#print axioms JsProof.Test262.IteratorResize.construct
#print axioms JsProof.Test262.IteratorResize.bounds
#print axioms JsProof.Test262.IteratorResize.measured
#print axioms JsProof.Test262.IteratorResize.room
#print axioms JsProof.Test262.IteratorResize.limit
#print axioms JsProof.Test262.IteratorResize.Decoded.cells
#print axioms JsProof.Test262.IteratorResize.rejected
#print axioms JsProof.Test262.IteratorResize.exhausted
#print axioms JsProof.Test262.IteratorResize.yielded
#print axioms JsProof.Test262.IteratorResize.updated
#print axioms JsProof.Test262.IteratorResize.trace
#print axioms JsProof.Test262.IteratorResize.execution
#print axioms JsProof.Test262.IteratorResize.expected_iff
#print axioms JsProof.Test262.IteratorResize.case_iff
#print axioms JsProof.Test262.IteratorResize.Checked.unique
#print axioms JsProof.Test262.IteratorResize.loops
#print axioms JsProof.Test262.IteratorResize.check_iff
#print axioms JsProof.Test262.IteratorResize.passBoth
#print axioms JsProof.Test262.IteratorResize.lexAll
#print axioms JsProof.Test262.IteratorResize.parse
#print axioms JsProof.Test262.IteratorResize.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem firstGrows : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(ArrayEntriesHelper(lengthTracking),[[0,2],[1,4],[2,6],[3,0]],rab,1,5*ctor.BYTES_PER_ELEMENT);}" = true :=
  by kernel_rfl

theorem keepsOffset : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(Array.prototype.values.call(lengthTracking),[2],rab,1,2*ctor.BYTES_PER_ELEMENT);}" = true :=
  by kernel_rfl

theorem stableBounds : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,2);TestIterationAndResize(Array.prototype.keys.call(lengthTracking),[0,1],rab,1,6*ctor.BYTES_PER_ELEMENT);}" = true :=
  by kernel_rfl

theorem lastStillChecks : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,1);assert.throws(TypeError,()=>{TestIterationAndResize(Array.prototype.keys.call(lengthTracking),null,rab,1,0);});}" = true :=
  by kernel_rfl

theorem invalidated : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,3);assert.throws(TypeError,()=>{TestIterationAndResize(ArrayEntriesHelper(lengthTracking),null,rab,1,2*ctor.BYTES_PER_ELEMENT);});}" = true :=
  by kernel_rfl

theorem missingSuffix : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(ArrayEntriesHelper(lengthTracking),[[0,2],[1,4],[2,6]],rab,1,5*ctor.BYTES_PER_ELEMENT);}" = false :=
  by kernel_rfl

theorem noResize : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,3*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(Array.prototype.values.call(lengthTracking),[6],rab,2,4*ctor.BYTES_PER_ELEMENT);}" = false :=
  by kernel_rfl

theorem wrongCause : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT);assert.throws(TypeError,()=>{TestIterationAndResize(ArrayEntriesHelper(lengthTracking),null,rab,1,3*ctor.BYTES_PER_ELEMENT);});}" = false :=
  by kernel_rfl

theorem differentBinding : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,1*ctor.BYTES_PER_ELEMENT,2);TestIterationAndResize(Array.prototype.keys.call(fixedLength),[0,1],rab,1,3*ctor.BYTES_PER_ELEMENT);}" = false :=
  by kernel_rfl

theorem nonzeroSuffix : accepted "for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,3*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(Array.prototype.values.call(lengthTracking),[6,8],rab,1,5*ctor.BYTES_PER_ELEMENT);}" = false :=
  by kernel_rfl

theorem inverted : accepted "function ArrayEntriesHelper(ta){return Array.prototype.entries.call(ta);}for(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,2*ctor.BYTES_PER_ELEMENT);TestIterationAndResize(ArrayEntriesHelper(lengthTracking),[[4,0]],rab,1,3*ctor.BYTES_PER_ELEMENT);}" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorResize

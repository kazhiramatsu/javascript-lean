import Test262IteratorResizeCallbackStage
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorResizeCallback.Staged.read
#print axioms JsProof.Test262.IteratorResizeCallback.Staged.assemble
#print axioms JsProof.Test262.IteratorResizeCallback.fits
#print axioms JsProof.Test262.IteratorResizeCallback.in_range
#print axioms JsProof.Test262.IteratorResizeCallback.length_read
#print axioms JsProof.Test262.IteratorResizeCallback.projected
#print axioms JsProof.Test262.IteratorResizeCallback.missing
#print axioms JsProof.Test262.IteratorResizeCallback.converted
#print axioms JsProof.Test262.IteratorResizeCallback.has_key
#print axioms JsProof.Test262.IteratorResizeCallback.get_key
#print axioms JsProof.Test262.IteratorResizeCallback.probe
#print axioms JsProof.Test262.IteratorResizeCallback.absent
#print axioms JsProof.Test262.IteratorResizeCallback.numeric
#print axioms JsProof.Test262.IteratorResizeCallback.exact_read
#print axioms JsProof.Test262.IteratorResizeCallback.normalized
#print axioms JsProof.Test262.IteratorResizeCallback.when_changed
#print axioms JsProof.Test262.IteratorResizeCallback.handled
#print axioms JsProof.Test262.IteratorResizeCallback.allocated
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.image
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.length
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.probe
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.callback
#print axioms JsProof.Test262.IteratorResizeCallback.physical
#print axioms JsProof.Test262.IteratorResizeCallback.Case.bound
#print axioms JsProof.Test262.IteratorResizeCallback.prepared
#print axioms JsProof.Test262.IteratorResizeCallback.traverses
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.event
#print axioms JsProof.Test262.IteratorResizeCallback.Physical.called
#print axioms JsProof.Test262.IteratorResizeCallback.expected_iff
#print axioms JsProof.Test262.IteratorResizeCallback.Verified.execution
#print axioms JsProof.Test262.IteratorResizeCallback.Verified.unique
#print axioms JsProof.Test262.IteratorResizeCallback.evaluate_iff
#print axioms JsProof.Test262.IteratorResizeCallback.unchanged
#print axioms JsProof.Test262.IteratorResizeCallback.stored
#print axioms JsProof.Test262.IteratorResizeCallback.replied
#print axioms JsProof.Test262.IteratorResizeCallback.slot_update
#print axioms JsProof.Test262.IteratorResizeCallback.tick_update
#print axioms JsProof.Test262.IteratorResizeCallback.logTrace
#print axioms JsProof.Test262.IteratorResizeCallback.State.chronological
#print axioms JsProof.Test262.IteratorResizeCallback.State.reached
#print axioms JsProof.Test262.IteratorResizeCallback.Case.start_extra
#print axioms JsProof.Test262.IteratorResizeCallback.Verified.trace
#print axioms JsProof.Test262.IteratorResizeCallback.Verified.chronological
#print axioms JsProof.Test262.IteratorResizeCallback.Verified.trigger
#print axioms JsProof.Test262.IteratorResizeCallback.case_iff
#print axioms JsProof.Test262.IteratorResizeCallback.loops
#print axioms JsProof.Test262.IteratorResizeCallback.check_iff
#print axioms JsProof.Test262.IteratorResizeCallback.passBoth
#print axioms JsProof.Test262.IteratorResizeCallback.Staged.empty
#print axioms JsProof.Test262.IteratorResizeCallback.Staged.cons
#print axioms JsProof.Test262.IteratorResizeCallback.Staged.checked
#print axioms JsProof.Test262.IteratorResizeCallback.Staged.passBoth
#print axioms JsProof.Test262.IteratorResizeCallback.lexAll
#print axioms JsProof.Test262.IteratorResizeCallback.parse
#print axioms JsProof.Test262.IteratorResizeCallback.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem seeded : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[0]);}\n" = true :=
  by kernel_rfl

theorem visitMissing : accepted "function ArrayFindHelper(ta,p){return Array.prototype.find.call(ta,p);}\nfor(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);const values=[];const resizeAfter=1;const resizeTo=1*ctor.BYTES_PER_ELEMENT;function CollectResize(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;}assert.sameValue(ArrayFindHelper(lengthTracking,CollectResize),undefined);assert.compareArray(values,[0,undefined,undefined,undefined]);}\n" = true :=
  by kernel_rfl

theorem mapped : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return n;}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const fixedLength=new ctor(rab,0,3);values=[];resizeAfter=1;resizeTo=2*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(fixedLength,ResizeMidIteration);assert.compareArray(values,[0]);}\n" = true :=
  by kernel_rfl

theorem selectNone : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTrackingWithOffset=new ctor(rab,3*ctor.BYTES_PER_ELEMENT);values=[];resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;assert.compareArray(ToNumbers(Array.prototype.filter.call(lengthTrackingWithOffset,ResizeMidIteration)),[]);assert.compareArray(values,[6]);}\n" = true :=
  by kernel_rfl

theorem reverse : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=2;resizeTo=1*ctor.BYTES_PER_ELEMENT;assert.sameValue(Array.prototype.findLastIndex.call(lengthTracking,ResizeMidIteration),-1);assert.compareArray(values,[6,4,undefined,0]);}\n" = true :=
  by kernel_rfl

theorem onlyBoolean : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=6*ctor.BYTES_PER_ELEMENT;assert(Array.prototype.every.call(lengthTracking,ResizeMidIteration));assert.compareArray(values,[0,2,4,6]);}\n" = true :=
  by kernel_rfl

theorem mustVisit : accepted "function ArrayFindHelper(ta,p){return Array.prototype.find.call(ta,p);}\nfor(let ctor of ctors){const rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);const values=[];const resizeAfter=1;const resizeTo=1*ctor.BYTES_PER_ELEMENT;function CollectResize(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return false;}assert.sameValue(ArrayFindHelper(lengthTracking,CollectResize),undefined);assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem noRevisit : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return n;}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const fixedLength=new ctor(rab,0,3);values=[];resizeAfter=1;resizeTo=2*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(fixedLength,ResizeMidIteration);assert.compareArray(values,[0,2]);}\n" = false :=
  by kernel_rfl

theorem noTrigger : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=7;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem operandNewline : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return\nCollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem truthyInsufficient : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);return n;}\nfor(let ctor of ctors){rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);values=[];resizeAfter=1;resizeTo=2*ctor.BYTES_PER_ELEMENT;assert(Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed'));assert.compareArray(values,[0,2]);}\n" = false :=
  by kernel_rfl

theorem suffix : accepted "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[0]);}\nextra();" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorResizeCallback

import Test262IteratorResizeCallbackStage
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback.Controls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorResizeCallback.typed_zero

def repairedCallback (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem folded : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ResizeBufferMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;Array.prototype.reduceRight.call(lengthTracking,ResizeBufferMidIteration,'seed');assert.compareArray(values,[6,4,2,0]);}\n" = true :=
  by kernel_rfl

theorem mappedZeros : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){return 0n;}return 0;}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(lengthTracking,ShrinkMidIteration);assert.compareArray(values,[0]);}\n" = true :=
  by kernel_rfl

theorem differentBinding : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ResizeBufferMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=7*ctor.BYTES_PER_ELEMENT;Array.prototype.reduceRight.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[6,4,2,0]);}\n" = false :=
  by kernel_rfl

theorem splitBars : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array| |ta instanceof BigUint64Array){return 0n;}return 0;}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(lengthTracking,ShrinkMidIteration);assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem wrongResult : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){return 0;}return 0;}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(lengthTracking,ShrinkMidIteration);assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem wrongSource : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(n instanceof BigInt64Array||ta instanceof BigUint64Array){return 0n;}return 0;}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(lengthTracking,ShrinkMidIteration);assert.compareArray(values,[0]);}\n" = false :=
  by kernel_rfl

theorem wrongTrace : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ShrinkMidIteration(n,ix,ta){CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);if(ta instanceof BigInt64Array||ta instanceof BigUint64Array){return 0n;}return 0;}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.map.call(lengthTracking,ShrinkMidIteration);assert.compareArray(values,[0,2]);}\n" = false :=
  by kernel_rfl

theorem seeded : repairedCallback "let values;let rab;let resizeAfter;let resizeTo;function ResizeMidIteration(acc,n){return CollectValuesAndResize(n,values,rab,resizeAfter,resizeTo);}\nfor(let ctor of ctors){values=[];rab=CreateRabForTest(ctor);const lengthTracking=new ctor(rab,0);resizeAfter=1;resizeTo=1*ctor.BYTES_PER_ELEMENT;Array.prototype.reduce.call(lengthTracking,ResizeMidIteration,'seed');assert.compareArray(values,[0]);}\n" = true :=
  by kernel_rfl
end JsProof.Test262.IteratorResizeCallback.Controls

#print axioms JsProof.Test262.IteratorResizeCallback.Controls.folded
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.mappedZeros
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.differentBinding
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.splitBars
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.wrongResult
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.wrongSource
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.wrongTrace
#print axioms JsProof.Test262.IteratorResizeCallback.Controls.seeded

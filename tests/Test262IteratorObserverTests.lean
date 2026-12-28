import Test262IteratorObserver
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObserver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Observed.forwarded_sound
#print axioms JsProof.Objects.Iteration.Observed.acquired
#print axioms JsProof.Objects.Iteration.Observed.retained
#print axioms JsProof.Objects.Iteration.Observed.unbranded
#print axioms JsProof.Objects.Iteration.Observed.leave_iff
#print axioms JsProof.Test262.IteratorObserver.proto_key
#print axioms JsProof.Test262.IteratorObserver.emitted
#print axioms JsProof.Test262.IteratorObserver.installed
#print axioms JsProof.Test262.IteratorObserver.called
#print axioms JsProof.Test262.IteratorObserver.reflected
#print axioms JsProof.Test262.IteratorObserver.afterTrap
#print axioms JsProof.Test262.IteratorObserver.acquired
#print axioms JsProof.Test262.IteratorObserver.left
#print axioms JsProof.Test262.IteratorObserver.observed
#print axioms JsProof.Test262.IteratorObserver.unchanged
#print axioms JsProof.Test262.IteratorObserver.invalid_untouched
#print axioms JsProof.Test262.IteratorObserver.run_iff
#print axioms JsProof.Test262.IteratorObserver.check_iff
#print axioms JsProof.Test262.IteratorObserver.Passed.unique
#print axioms JsProof.Test262.IteratorObserver.passBoth
#print axioms JsProof.Test262.IteratorObserver.lexAll
#print axioms JsProof.Test262.IteratorObserver.parse
#print axioms JsProof.Test262.IteratorObserver.Program.both

def matchesScript (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem atReturn : matchesScript "const calls=[];const iter=TemporalHelpers.propertyBagObserver(calls,{return(){return {value:\"hello\",done:false};},},\"x\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",]);wrapper.return();assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",\"get x.return\"]);" = true :=
  by kernel_rfl

theorem earlyReturn : matchesScript "const calls=[];const iter=TemporalHelpers.propertyBagObserver(calls,{return(){return {value:\"hello\",done:false};},},\"x\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",\"get x.return\"]);wrapper.return();assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",\"get x.return\"]);" = false :=
  by kernel_rfl

theorem skipReturn : matchesScript "const calls=[];const iter=TemporalHelpers.propertyBagObserver(calls,{return(){return {value:\"hello\",done:false};},},\"x\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",]);wrapper.return();assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\"]);" = false :=
  by kernel_rfl

theorem capturedAndApplied : matchesScript "const calls=[];const expectedIteratorResult={value:null,done:false};const originalIter={return(){return expectedIteratorResult;},};TemporalHelpers.observeMethod(calls,originalIter,\"return\",\"callee\");const iter=TemporalHelpers.propertyBagObserver(calls,originalIter,\"reader\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\"]);assert.sameValue(wrapper.return(),expectedIteratorResult);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\",\"get reader.return\",\"call callee.return\",]);" = true :=
  by kernel_rfl

theorem wrongObserver : matchesScript "const calls=[];const expectedIteratorResult={value:null,done:false};const originalIter={return(){return expectedIteratorResult;},};TemporalHelpers.observeMethod(calls,originalIter,\"return\",\"callee\");const iter=TemporalHelpers.propertyBagObserver(calls,originalIter,\"reader\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\"]);assert.sameValue(wrapper.return(),expectedIteratorResult);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\",\"get reader.return\",\"call reader.return\",]);" = false :=
  by kernel_rfl

theorem readBeforeCall : matchesScript "const calls=[];const expectedIteratorResult={value:null,done:false};const originalIter={return(){return expectedIteratorResult;},};TemporalHelpers.observeMethod(calls,originalIter,\"return\",\"callee\");const iter=TemporalHelpers.propertyBagObserver(calls,originalIter,\"reader\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\"]);assert.sameValue(wrapper.return(),expectedIteratorResult);assert.compareArray(calls,[\"get reader[Symbol.iterator]\",\"get reader.next\",\"call callee.return\",\"get reader.return\",]);" = false :=
  by kernel_rfl

theorem invalidBrand : matchesScript "const WrapForValidIteratorPrototype=Object.getPrototypeOf(Iterator.from({}));{assert.throws(TypeError,function(){WrapForValidIteratorPrototype.return.call({});});}{const originalIter={return(){return {value:42n,done:false};},};const calls=[];TemporalHelpers.observeMethod(calls,originalIter,\"return\",\"source\");const iter=TemporalHelpers.propertyBagObserver(calls,originalIter,\"source\");assert.throws(TypeError,function(){WrapForValidIteratorPrototype.return.call(iter);});assert.compareArray(calls,[]);}" = true :=
  by kernel_rfl

theorem invalidReads : matchesScript "const WrapForValidIteratorPrototype=Object.getPrototypeOf(Iterator.from({}));{assert.throws(TypeError,function(){WrapForValidIteratorPrototype.return.call({});});}{const originalIter={return(){return {value:42n,done:false};},};const calls=[];TemporalHelpers.observeMethod(calls,originalIter,\"return\",\"source\");const iter=TemporalHelpers.propertyBagObserver(calls,originalIter,\"source\");assert.throws(TypeError,function(){WrapForValidIteratorPrototype.return.call(iter);});assert.compareArray(calls,['get source.return']);}" = false :=
  by kernel_rfl

theorem newlineASI : matchesScript "const calls=[];const iter=TemporalHelpers.propertyBagObserver(calls,{return(){return\n{value:\"hello\",done:false};},},\"x\");const wrapper=Iterator.from(iter);assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",]);wrapper.return();assert.compareArray(calls,[\"get x[Symbol.iterator]\",\"get x.next\",\"get x.return\"]);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorObserver

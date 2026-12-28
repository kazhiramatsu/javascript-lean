import Test262AsyncIteratorNames
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorNames.reserved
#print axioms JsProof.Test262.AsyncIteratorNames.rendered
#print axioms JsProof.Test262.AsyncIteratorNames.allocated
#print axioms JsProof.Test262.AsyncIteratorNames.entry
#print axioms JsProof.Test262.AsyncIteratorNames.reflected
#print axioms JsProof.Test262.AsyncIteratorNames.inspected
#print axioms JsProof.Test262.AsyncIteratorNames.pending
#print axioms JsProof.Test262.AsyncIteratorNames.scheduled
#print axioms JsProof.Test262.AsyncIteratorNames.resolved
#print axioms JsProof.Test262.AsyncIteratorNames.before_next
#print axioms JsProof.Test262.AsyncIteratorNames.answered
#print axioms JsProof.Test262.AsyncIteratorNames.at_index
#print axioms JsProof.Test262.AsyncIteratorNames.once
#print axioms JsProof.Test262.AsyncIteratorNames.run_iff
#print axioms JsProof.Test262.AsyncIteratorNames.completion
#print axioms JsProof.Test262.AsyncIteratorNames.indices
#print axioms JsProof.Test262.AsyncIteratorNames.exact_calls
#print axioms JsProof.Test262.AsyncIteratorNames.observed_arrays
#print axioms JsProof.Test262.AsyncIteratorNames.check_iff
#print axioms JsProof.Test262.AsyncIteratorNames.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorNames.passBoth
#print axioms JsProof.Test262.AsyncIteratorNames.lexAll
#print axioms JsProof.Test262.AsyncIteratorNames.parse
#print axioms JsProof.Test262.AsyncIteratorNames.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem case_first : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([7],mapping);assert.compareArray(result,[21]);assert.compareArray(calls,expected);});" = true :=
  by kernel_rfl

theorem case_iteration : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\",\"run\",\"get thenable_1.then\",\"call thenable_1.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([4,7],mapping);assert.compareArray(result,[12,21]);assert.compareArray(calls,expected);});" = true :=
  by kernel_rfl

theorem case_none : accepted "const calls=[];const expected=[];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([],mapping);assert.compareArray(result,[]);assert.compareArray(calls,expected);});" = true :=
  by kernel_rfl

theorem case_duplicate : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\",\"call thenable_0.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([7],mapping);assert.compareArray(result,[21]);assert.compareArray(calls,expected);});" = false :=
  by kernel_rfl

theorem case_value : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([7],mapping);assert.compareArray(result,[18]);assert.compareArray(calls,expected);});" = false :=
  by kernel_rfl

theorem case_renamed : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${val}`;return TemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([7],mapping);assert.compareArray(result,[21]);assert.compareArray(calls,expected);});" = false :=
  by kernel_rfl

theorem case_line : accepted "const calls=[];const expected=[\"run\",\"get thenable_0.then\",\"call thenable_0.then\"];function mapping(val,ix){calls.push(\"run\");const thenableName=`thenable_${ix}`;return\nTemporalHelpers.propertyBagObserver(calls,{then(resolve,reject){calls.push(`call ${thenableName}.then`);resolve(val*3);}},thenableName)}asyncTest(async()=>{const result=await Array.fromAsync([7],mapping);assert.compareArray(result,[21]);assert.compareArray(calls,expected);});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorNames

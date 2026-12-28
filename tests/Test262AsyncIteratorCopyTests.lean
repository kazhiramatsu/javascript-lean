import Test262AsyncIteratorCopy
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorCopy.verify
#print axioms JsProof.Test262.AsyncIteratorCopy.Read.adjacent
#print axioms JsProof.Test262.AsyncIteratorCopy.promised
#print axioms JsProof.Test262.AsyncIteratorCopy.fresh_receiver
#print axioms JsProof.Test262.AsyncIteratorCopy.getV_read
#print axioms JsProof.Test262.AsyncIteratorCopy.initialized
#print axioms JsProof.Test262.AsyncIteratorCopy.saved_method
#print axioms JsProof.Test262.AsyncIteratorCopy.write_key
#print axioms JsProof.Test262.AsyncIteratorCopy.popped
#print axioms JsProof.Test262.AsyncIteratorCopy.changed
#print axioms JsProof.Test262.AsyncIteratorCopy.preserves
#print axioms JsProof.Test262.AsyncIteratorCopy.plain_value
#print axioms JsProof.Test262.AsyncIteratorCopy.recorded
#print axioms JsProof.Test262.AsyncIteratorCopy.native_value
#print axioms JsProof.Test262.AsyncIteratorCopy.events
#print axioms JsProof.Test262.AsyncIteratorCopy.read_result
#print axioms JsProof.Test262.AsyncIteratorCopy.separate
#print axioms JsProof.Test262.AsyncIteratorCopy.await_fifo
#print axioms JsProof.Test262.AsyncIteratorCopy.captured
#print axioms JsProof.Test262.AsyncIteratorCopy.ordered
#print axioms JsProof.Test262.AsyncIteratorCopy.paused
#print axioms JsProof.Test262.AsyncIteratorCopy.match_value
#print axioms JsProof.Test262.AsyncIteratorCopy.observed
#print axioms JsProof.Test262.AsyncIteratorCopy.run_to_completion
#print axioms JsProof.Test262.AsyncIteratorCopy.first_request
#print axioms JsProof.Test262.AsyncIteratorCopy.settlement
#print axioms JsProof.Test262.AsyncIteratorCopy.run_iff
#print axioms JsProof.Test262.AsyncIteratorCopy.delivered_once
#print axioms JsProof.Test262.AsyncIteratorCopy.check_iff
#print axioms JsProof.Test262.AsyncIteratorCopy.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorCopy.passBoth
#print axioms JsProof.Test262.AsyncIteratorCopy.lexAll
#print axioms JsProof.Test262.AsyncIteratorCopy.parse
#print axioms JsProof.Test262.AsyncIteratorCopy.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem copied : accepted "asyncTest(async function(){const items=[9,3];const promise=Array.fromAsync(items);items[0]=4;items[1]=8;items.push(5);const result=await promise;assert.compareArray(result,[9,8,5]);});" = true :=
  by kernel_rfl

theorem firstUnchanged : accepted "asyncTest(async function(){const items=[2];const promise=Array.fromAsync(items);items[0]=6;const result=await promise;assert.compareArray(result,[6]);});" = false :=
  by kernel_rfl

theorem emptyStaysDone : accepted "asyncTest(async function(){const items=[];const promise=Array.fromAsync(items);items.push(2);const result=await promise;assert.compareArray(result,[2]);});" = false :=
  by kernel_rfl

theorem removed : accepted "asyncTest(async function(){const items=[7,5];const promise=Array.fromAsync(items);items.pop();const result=await promise;assert.compareArray(result,[7]);});" = true :=
  by kernel_rfl

theorem holes : accepted "asyncTest(async function(){const expected=[undefined,5];const input={length:2,1:Promise.resolve(5),2:6};const output=await Array.fromAsync(input);assert.compareArray(output,expected);});" = true :=
  by kernel_rfl

theorem wrapped : accepted "asyncTest(async function(){const expected=[6];const input=[Promise.resolve(6)].values();const output=await Array.fromAsync(input);assert.compareArray(output,expected);});" = true :=
  by kernel_rfl

theorem proto : accepted "asyncTest(async function(){Boolean.prototype.length=1;Boolean.prototype[0]=7;const result=await Array.fromAsync(true);assert.compareArray(result,[7]);});" = true :=
  by kernel_rfl

theorem pair : accepted "asyncTest(async function(){const result=await Array.fromAsync(\"🚲\");assert.compareArray(result,[\"🚲\"]);});" = true :=
  by kernel_rfl

theorem lineBreak : accepted "asyncTest(async\nfunction(){const items=[2];const promise=Array.fromAsync(items);const result=await promise;assert.compareArray(result,[2]);});" = false :=
  by kernel_rfl

theorem unexpected : accepted "asyncTest(async function(){const items=[];const promise=Array.fromAsync(items);const result=await promise;assert.compareArray(result,[]);});throw 0;" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorCopy

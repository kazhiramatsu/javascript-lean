import Test262AsyncIteratorIsolation
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorIsolation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.AsyncIteratorIsolation.privateSymbols
#print axioms JsProof.Test262.AsyncIteratorIsolation.intrinsic_untouched
#print axioms JsProof.Test262.AsyncIteratorIsolation.probed
#print axioms JsProof.Test262.AsyncIteratorIsolation.placed
#print axioms JsProof.Test262.AsyncIteratorIsolation.selected
#print axioms JsProof.Test262.AsyncIteratorIsolation.prepared
#print axioms JsProof.Test262.AsyncIteratorIsolation.frozen
#print axioms JsProof.Test262.AsyncIteratorIsolation.restored
#print axioms JsProof.Test262.AsyncIteratorIsolation.launched
#print axioms JsProof.Test262.AsyncIteratorIsolation.run_iff
#print axioms JsProof.Test262.AsyncIteratorIsolation.delivered_once
#print axioms JsProof.Test262.AsyncIteratorIsolation.original_value
#print axioms JsProof.Test262.AsyncIteratorIsolation.inactive
#print axioms JsProof.Test262.AsyncIteratorIsolation.check_iff
#print axioms JsProof.Test262.AsyncIteratorIsolation.Passed.unique
#print axioms JsProof.Test262.AsyncIteratorIsolation.passBoth
#print axioms JsProof.Test262.AsyncIteratorIsolation.lexAll
#print axioms JsProof.Test262.AsyncIteratorIsolation.parse
#print axioms JsProof.Test262.AsyncIteratorIsolation.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem same_spelling : accepted "asyncTest(async function(){const originalSymbol=globalThis.Symbol;const fakeIteratorSymbol=Symbol(\"same\");const fakeAsyncIteratorSymbol=Symbol(\"same\");globalThis.Symbol={iterator:fakeIteratorSymbol,asyncIterator:fakeAsyncIteratorSymbol,};const input={length:1,0:17,[fakeIteratorSymbol](){throw new Test262Error(\"one\");},[fakeAsyncIteratorSymbol](){throw new Test262Error(\"two\");}};const output=await Array.fromAsync(input);assert.compareArray(output,[17]);globalThis.Symbol=originalSymbol;});" = true :=
  by kernel_rfl

theorem unused : accepted "asyncTest(async function(){const arrayIterator=[].values();const IntrinsicArrayIteratorPrototype=Object.getPrototypeOf(arrayIterator);const intrinsicArrayIteratorPrototypeNext=IntrinsicArrayIteratorPrototype.next;try{// “sample”\nIntrinsicArrayIteratorPrototype.next=function fakeNext(){throw new Test262Error(\"one\"+\"two\",);};const expected=[3,undefined];const input={length:2,0:3};const output=await Array.fromAsync(input);assert.compareArray(output,expected);}finally{IntrinsicArrayIteratorPrototype.next=intrinsicArrayIteratorPrototypeNext;}});" = true :=
  by kernel_rfl

theorem wrong : accepted "asyncTest(async function(){const arrayIterator=[].values();const IntrinsicArrayIteratorPrototype=Object.getPrototypeOf(arrayIterator);const intrinsicArrayIteratorPrototypeNext=IntrinsicArrayIteratorPrototype.next;try{// “sample”\nIntrinsicArrayIteratorPrototype.next=function fakeNext(){throw new Test262Error(\"one\"+\"two\",);};const expected=[3,0];const input={length:2,0:3};const output=await Array.fromAsync(input);assert.compareArray(output,expected);}finally{IntrinsicArrayIteratorPrototype.next=intrinsicArrayIteratorPrototypeNext;}});" = false :=
  by kernel_rfl

theorem noRestore : accepted "asyncTest(async function(){const originalSymbol=globalThis.Symbol;const fakeIteratorSymbol=Symbol(\"same\");const fakeAsyncIteratorSymbol=Symbol(\"same\");globalThis.Symbol={iterator:fakeIteratorSymbol,asyncIterator:fakeAsyncIteratorSymbol,};const input={length:1,0:17,[fakeIteratorSymbol](){throw new Test262Error(\"one\");},[fakeAsyncIteratorSymbol](){throw new Test262Error(\"two\");}};const output=await Array.fromAsync(input);assert.compareArray(output,[17]);});" = false :=
  by kernel_rfl

theorem changed : accepted "asyncTest(async function(){const originalSymbol=globalThis.Symbol;const fakeIteratorSymbol=Symbol(\"same\");const fakeAsyncIteratorSymbol=Symbol(\"same\");globalThis.Symbol={iterator:fakeIteratorSymbol,asyncIterator:fakeAsyncIteratorSymbol,};const input={length:1,0:17,[fakeIteratorSymbol](){throw new Test262Error(\"one\");},[Symbol.asyncIterator](){throw new Test262Error(\"two\");}};const output=await Array.fromAsync(input);assert.compareArray(output,[17]);globalThis.Symbol=originalSymbol;});" = false :=
  by kernel_rfl

theorem line : accepted "asyncTest(async function(){const arrayIterator=[].values();const IntrinsicArrayIteratorPrototype=Object.getPrototypeOf(arrayIterator);const intrinsicArrayIteratorPrototypeNext=IntrinsicArrayIteratorPrototype.next;try{// “sample”\nIntrinsicArrayIteratorPrototype.next=function fakeNext(){throw\nnew Test262Error(\"one\"+\"two\",);};const expected=[3,undefined];const input={length:2,0:3};const output=await Array.fromAsync(input);assert.compareArray(output,expected);}finally{IntrinsicArrayIteratorPrototype.next=intrinsicArrayIteratorPrototypeNext;}});" = false :=
  by kernel_rfl

theorem edited : accepted "asyncTest(async function(){const arrayIterator=[].values();const IntrinsicArrayIteratorPrototype=Object.getPrototypeOf(arrayIterator);const intrinsicArrayIteratorPrototypeNext=IntrinsicArrayIteratorPrototype.next;try{// “sample”\nIntrinsicArrayIteratorPrototype.next=function fakeNext(){throw new Test262Error(\"one\"+\"two\",);};const expected=[3,undefined];const input={length:2,0:3};const output=await Array.fromAsync(input);assert.compareArray(output,expected);}finally{IntrinsicArrayIteratorPrototype.next=arrayIterator;}});" = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorIsolation

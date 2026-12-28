import Test262IteratorConcatMeta
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorConcatMeta.method
#print axioms JsProof.Test262.IteratorConcatMeta.probed
#print axioms JsProof.Test262.IteratorConcatMeta.function_type
#print axioms JsProof.Test262.IteratorConcatMeta.inspected_helper
#print axioms JsProof.Test262.IteratorConcatMeta.mapped
#print axioms JsProof.Test262.IteratorConcatMeta.helpers_iff
#print axioms JsProof.Test262.IteratorConcatMeta.reaches
#print axioms JsProof.Test262.IteratorConcatMeta.run_iff
#print axioms JsProof.Test262.IteratorConcatMeta.Complete.unique
#print axioms JsProof.Test262.IteratorConcatMeta.accept_iff
#print axioms JsProof.Test262.IteratorConcatMeta.passBoth
#print axioms JsProof.Test262.IteratorConcatMeta.lexAll
#print axioms JsProof.Test262.IteratorConcatMeta.parse
#print axioms JsProof.Test262.IteratorConcatMeta.Program.both
#print axioms JsProof.Test262.IteratorConcatMeta.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem zero_length : accepted "verifyProperty(Iterator.concat,'length',{value:0,writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem wrong_length : accepted "verifyProperty(Iterator.concat,'length',{value:1,writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem name : accepted "verifyProperty(Iterator.concat,'name',{value:'concat',writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem no_helper : accepted "verifyProperty(Iterator.concat,'name',{value:'concat',writable:false,enumerable:false,configurable:true});" Program.both = false :=
  by kernel_rfl

theorem bad_flags : accepted "verifyProperty(Iterator.concat,'name',{value:'concat',writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem slot : accepted "verifyProperty(Iterator,'concat',{value:Iterator.concat,writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem category : accepted "assert.sameValue(typeof Iterator.concat,'function');" Program.both = true :=
  by kernel_rfl

theorem not_a_constructor : accepted "assert.throws(TypeError,()=>{new Iterator.concat();},'no [[Construct]]');" Program.both = true :=
  by kernel_rfl

theorem parent : accepted "assert.sameValue(Object.getPrototypeOf(Iterator.concat),Function.prototype);" Program.both = true :=
  by kernel_rfl

theorem base_test : accepted "var iter=Iterator.concat();assert(iter instanceof Iterator);var customIter={next(){return {done:false,value:3};}};iter=Iterator.concat({[Symbol.iterator](){return customIter;}});assert(iter instanceof Iterator);" Program.both = true :=
  by kernel_rfl

theorem same_parent : accepted "const iteratorHelperPrototype=Object.getPrototypeOf([].values().map(v=>v));const iteratorWithoutArguments=Iterator.concat();assert.sameValue(Object.getPrototypeOf(iteratorWithoutArguments),iteratorHelperPrototype);assert.sameValue(iteratorWithoutArguments.next,iteratorHelperPrototype.next);assert.sameValue(iteratorWithoutArguments.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithoutArguments),'[object Iterator Helper]');const iterable={[Symbol.iterator](){return {next(){return {done:false,value:7n};}};}};const iteratorWithIterable=Iterator.concat(iterable);assert.sameValue(Object.getPrototypeOf(iteratorWithIterable),iteratorHelperPrototype);assert.sameValue(iteratorWithIterable.next,iteratorHelperPrototype.next);assert.sameValue(iteratorWithIterable.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithIterable),'[object Iterator Helper]');" Program.both = true :=
  by kernel_rfl

theorem wrong_tag : accepted "const iteratorHelperPrototype=Object.getPrototypeOf([].values().map(v=>v));const iteratorWithoutArguments=Iterator.concat();assert.sameValue(Object.getPrototypeOf(iteratorWithoutArguments),iteratorHelperPrototype);assert.sameValue(iteratorWithoutArguments.next,iteratorHelperPrototype.next);assert.sameValue(iteratorWithoutArguments.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithoutArguments),'[object Iterator]');const iterable={[Symbol.iterator](){return {next(){return {done:false,value:7n};}};}};const iteratorWithIterable=Iterator.concat(iterable);assert.sameValue(Object.getPrototypeOf(iteratorWithIterable),iteratorHelperPrototype);assert.sameValue(iteratorWithIterable.next,iteratorHelperPrototype.next);assert.sameValue(iteratorWithIterable.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithIterable),'[object Iterator Helper]');" Program.both = false :=
  by kernel_rfl

theorem wrong_member : accepted "const iteratorHelperPrototype=Object.getPrototypeOf([].values().map(v=>v));const iteratorWithoutArguments=Iterator.concat();assert.sameValue(Object.getPrototypeOf(iteratorWithoutArguments),iteratorHelperPrototype);assert.sameValue(iteratorWithoutArguments.next,iteratorHelperPrototype.return);assert.sameValue(iteratorWithoutArguments.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithoutArguments),'[object Iterator Helper]');const iterable={[Symbol.iterator](){return {next(){return {done:false,value:7n};}};}};const iteratorWithIterable=Iterator.concat(iterable);assert.sameValue(Object.getPrototypeOf(iteratorWithIterable),iteratorHelperPrototype);assert.sameValue(iteratorWithIterable.next,iteratorHelperPrototype.next);assert.sameValue(iteratorWithIterable.return,iteratorHelperPrototype.return);assert.sameValue(Object.prototype.toString.call(iteratorWithIterable),'[object Iterator Helper]');" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorConcatMeta

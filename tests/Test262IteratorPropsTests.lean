import Test262IteratorProps
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.Setter.entry_iff
#print axioms JsProof.Objects.Iteration.Setter.cannot_write_home
#print axioms JsProof.Objects.Iteration.Setter.needs_object
#print axioms JsProof.Objects.Iteration.Setter.child_iff
#print axioms JsProof.Objects.Iteration.Setter.fresh_child
#print axioms JsProof.Objects.Iteration.Setter.closed_child
#print axioms JsProof.Objects.Iteration.Setter.strict_failure
#print axioms JsProof.Objects.Iteration.Dispose.run_iff
#print axioms JsProof.Objects.Iteration.Dispose.no_method
#print axioms JsProof.Objects.Iteration.Dispose.discarded
#print axioms JsProof.Objects.Iteration.Dispose.body_failure
#print axioms JsProof.Objects.Iteration.Dispose.getter_failure
#print axioms JsProof.Objects.Iteration.Dispose.not_callable
#print axioms JsProof.Test262.IteratorProps.separate
#print axioms JsProof.Test262.IteratorProps.parent_of
#print axioms JsProof.Test262.IteratorProps.discovered
#print axioms JsProof.Test262.IteratorProps.method_found
#print axioms JsProof.Test262.IteratorProps.verified
#print axioms JsProof.Test262.IteratorProps.function_type
#print axioms JsProof.Test262.IteratorProps.recorded
#print axioms JsProof.Test262.IteratorProps.data_read
#print axioms JsProof.Test262.IteratorProps.checked
#print axioms JsProof.Test262.IteratorProps.inspected
#print axioms JsProof.Test262.IteratorProps.identity_object
#print axioms JsProof.Test262.IteratorProps.element_count
#print axioms JsProof.Test262.IteratorProps.every_value
#print axioms JsProof.Test262.IteratorProps.unchanged
#print axioms JsProof.Test262.IteratorProps.Disposal.returned_ok
#print axioms JsProof.Test262.IteratorProps.Disposal.effects
#print axioms JsProof.Test262.IteratorProps.Disposal.called_once
#print axioms JsProof.Test262.IteratorProps.Disposal.issued_ok
#print axioms JsProof.Test262.IteratorProps.Accessor.detached
#print axioms JsProof.Test262.IteratorProps.Accessor.setter
#print axioms JsProof.Test262.IteratorProps.Accessor.direct_home
#print axioms JsProof.Test262.IteratorProps.Accessor.direct_primitive
#print axioms JsProof.Test262.IteratorProps.Accessor.observed
#print axioms JsProof.Test262.IteratorProps.Accessor.assignment_throw
#print axioms JsProof.Test262.IteratorProps.Accessor.rejected
#print axioms JsProof.Test262.IteratorProps.Accessor.distinct
#print axioms JsProof.Test262.IteratorProps.Accessor.frozen
#print axioms JsProof.Test262.IteratorProps.Accessor.concatenated
#print axioms JsProof.Test262.IteratorProps.Accessor.child_write
#print axioms JsProof.Test262.IteratorProps.Accessor.existing_write
#print axioms JsProof.Test262.IteratorProps.Accessor.order
#print axioms JsProof.Test262.IteratorProps.executed
#print axioms JsProof.Test262.IteratorProps.accepted
#print axioms JsProof.Test262.IteratorProps.exclusive
#print axioms JsProof.Test262.IteratorProps.passBoth
#print axioms JsProof.Test262.IteratorProps.lexAll
#print axioms JsProof.Test262.IteratorProps.parse
#print axioms JsProof.Test262.IteratorProps.Program.both
#print axioms JsProof.Test262.IteratorProps.Program.helpers
#print axioms JsProof.Test262.IteratorProps.Program.disposal
#print axioms JsProof.Test262.IteratorProps.Program.disposalHelpers

def acceptedScript (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem identityPreserves : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));const getIterator=IteratorPrototype[Symbol.iterator];const thisValues=[2n,{},null,Symbol(),undefined];for(const thisValue of thisValues){assert.sameValue(getIterator.call(thisValue),thisValue);}" Program.both = true :=
  by kernel_rfl

theorem missingLoopValue : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));const getIterator=IteratorPrototype[Symbol.iterator];const thisValues=[2n,{},null,Symbol(),undefined];for(const thisValue of thisValues){assert.sameValue(getIterator.call(thisValue),undefined);}" Program.both = false :=
  by kernel_rfl

theorem primitiveMetadata : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));verifyProperty(IteratorPrototype[Symbol.iterator],'name',{value:'[Symbol.iterator]',writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem functionName : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));verifyProperty(IteratorPrototype[Symbol.dispose],'name',{value:'[Symbol.dispose]',writable:false,enumerable:false,configurable:true});" Program.disposalHelpers = true :=
  by kernel_rfl

theorem wrongHelper : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));verifyProperty(IteratorPrototype[Symbol.iterator],'name',{value:'[Symbol.iterator]',writable:false,enumerable:false,configurable:true});" Program.both = false :=
  by kernel_rfl

theorem missingData : acceptedScript "let desc=Object.getOwnPropertyDescriptor(Iterator.prototype,'constructor');assert.sameValue(typeof desc.set,'function');assert.sameValue(desc.value,undefined);" Program.both = true :=
  by kernel_rfl

theorem wrongData : acceptedScript "let desc=Object.getOwnPropertyDescriptor(Iterator.prototype,Symbol.toStringTag);assert.sameValue(desc.writable,false);" Program.both = false :=
  by kernel_rfl

theorem abstractDisposal : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));const iter=Object.create(IteratorPrototype);var returnCalled=false;var argumentCount=9;iter.return=function(){argumentCount=arguments.length;returnCalled=true;return {done:false};};iter[Symbol.dispose]();assert.sameValue(returnCalled,true);assert.sameValue(argumentCount,0);" Program.disposal = true :=
  by kernel_rfl

theorem badDisposal : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));const iter=Object.create(IteratorPrototype);var returnCalled=false;var argumentCount=9;iter.return=function(){argumentCount=arguments.length;returnCalled=true;return {done:false};};iter[Symbol.dispose]();assert.sameValue(returnCalled,true);assert.sameValue(argumentCount,1);" Program.disposal = false :=
  by kernel_rfl

theorem noReturnMethod : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(IteratorPrototype[Symbol.dispose](),undefined);" Program.disposal = true :=
  by kernel_rfl

theorem wrongEdition : acceptedScript "const IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(IteratorPrototype[Symbol.dispose](),undefined);" Program.both = false :=
  by kernel_rfl

theorem assignAfterFreeze : acceptedScript "let IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()))\nlet sentinel='hi';let {get,set}=Object.getOwnPropertyDescriptor(Iterator.prototype,Symbol.toStringTag);assert.sameValue(Iterator.prototype[Symbol.toStringTag],'Iterator');assert.sameValue(get.call(),'Iterator');assert.throws(TypeError,()=>set.call(4,'x'));assert.throws(TypeError,()=>IteratorPrototype[Symbol.toStringTag]='y');assert.sameValue(Iterator.prototype[Symbol.toStringTag],'Iterator');assert.sameValue(get.call(),'Iterator');let FakeGeneratorPrototype=Object.create(IteratorPrototype);Object.freeze(IteratorPrototype);FakeGeneratorPrototype[Symbol.toStringTag]=sentinel;assert.sameValue(FakeGeneratorPrototype[Symbol.toStringTag],sentinel);assert.sameValue(Iterator.prototype[Symbol.toStringTag],'Iterator');assert.sameValue(get.call(),'Iterator');let o={[Symbol.toStringTag]:sentinel+'b'};set.call(o,sentinel);assert.sameValue(o[Symbol.toStringTag],sentinel);assert.sameValue(Iterator.prototype[Symbol.toStringTag],'Iterator');assert.sameValue(get.call(),'Iterator');" Program.both = true :=
  by kernel_rfl

theorem objectSentinel : acceptedScript "let IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()))\nlet sentinel={};let {get,set}=Object.getOwnPropertyDescriptor(Iterator.prototype,'constructor');assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);assert.throws(TypeError,()=>set.call(4,'x'));assert.throws(TypeError,()=>IteratorPrototype.constructor='y');assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);let FakeGeneratorPrototype=Object.create(IteratorPrototype);Object.freeze(IteratorPrototype);FakeGeneratorPrototype.constructor=sentinel;assert.sameValue(FakeGeneratorPrototype.constructor,sentinel);assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);let o={constructor:sentinel+'b'};set.call(o,sentinel);assert.sameValue(o.constructor,sentinel);assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);" Program.both = true :=
  by kernel_rfl

theorem missingASI : acceptedScript "let IteratorPrototype=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]())) let sentinel={};let {get,set}=Object.getOwnPropertyDescriptor(Iterator.prototype,'constructor');assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);assert.throws(TypeError,()=>set.call(4,'x'));assert.throws(TypeError,()=>IteratorPrototype.constructor='y');assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);let FakeGeneratorPrototype=Object.create(IteratorPrototype);Object.freeze(IteratorPrototype);FakeGeneratorPrototype.constructor=sentinel;assert.sameValue(FakeGeneratorPrototype.constructor,sentinel);assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);let o={constructor:sentinel+'b'};set.call(o,sentinel);assert.sameValue(o.constructor,sentinel);assert.sameValue(Iterator.prototype.constructor,Iterator);assert.sameValue(get.call(),Iterator);" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorProps

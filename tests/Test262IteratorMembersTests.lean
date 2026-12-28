import Test262IteratorMembers
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorMembers.roots
#print axioms JsProof.Test262.IteratorMembers.method
#print axioms JsProof.Test262.IteratorMembers.scope_holder
#print axioms JsProof.Test262.IteratorMembers.edition
#print axioms JsProof.Test262.IteratorMembers.installed
#print axioms JsProof.Test262.IteratorMembers.same_this
#print axioms JsProof.Test262.IteratorMembers.returned
#print axioms JsProof.Test262.IteratorMembers.tested
#print axioms JsProof.Test262.IteratorMembers.Site.located
#print axioms JsProof.Test262.IteratorMembers.inspected
#print axioms JsProof.Test262.IteratorMembers.tested_length
#print axioms JsProof.Test262.IteratorMembers.checked_length
#print axioms JsProof.Test262.IteratorMembers.run_iff
#print axioms JsProof.Test262.IteratorMembers.Complete.unique
#print axioms JsProof.Test262.IteratorMembers.accept_iff
#print axioms JsProof.Test262.IteratorMembers.passBoth
#print axioms JsProof.Test262.IteratorMembers.lexAll
#print axioms JsProof.Test262.IteratorMembers.parse
#print axioms JsProof.Test262.IteratorMembers.Program.both
#print axioms JsProof.Test262.IteratorMembers.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem lookup : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Array,Symbol.species).get;assert.sameValue(accessor.call(thisVal),thisVal,'self');" Program.both = true :=
  by kernel_rfl

theorem wrong_receiver : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Array,Symbol.species).get;assert.sameValue(accessor.call(Array),thisVal,'self');" Program.both = false :=
  by kernel_rfl

theorem helper_mismatch : accepted "var thisVal={};var accessor=Object.getOwnPropertyDescriptor(Array,Symbol.species).get;assert.sameValue(accessor.call(thisVal),thisVal,'self');" Program.helpers = false :=
  by kernel_rfl

theorem arity : accepted "assert.sameValue(Array.prototype.flatMap.length,1,\"A\");verifyProperty(Array.prototype.flatMap,\"length\",{enumerable:false,writable:false,configurable:true,});" Program.helpers = true :=
  by kernel_rfl

theorem other_path : accepted "assert.sameValue(Array.prototype.flatMap.length,1,\"A\");verifyProperty(Array.prototype.flat,\"length\",{enumerable:false,writable:false,configurable:true,});" Program.helpers = false :=
  by kernel_rfl

theorem bad_arity : accepted "assert.sameValue(Array.prototype.flat.length,1,\"A\");verifyProperty(Array.prototype.flat,\"length\",{enumerable:false,writable:false,configurable:true,});" Program.helpers = false :=
  by kernel_rfl

theorem hidden : accepted "verifyProperty(Array.prototype,Symbol.unscopables,{writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem wrong_flags : accepted "verifyProperty(Array.prototype,Symbol.unscopables,{writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem setterless : accepted "var desc=Object.getOwnPropertyDescriptor(Array,Symbol.species);assert.sameValue(desc.set,undefined,'setter');assert.sameValue(typeof desc.get,\"function\");verifyNotWritable(Array,Symbol.species,Symbol.species);verifyNotEnumerable(Array,Symbol.species);verifyConfigurable(Array,Symbol.species);" Program.helpers = true :=
  by kernel_rfl

theorem changed_symbol : accepted "var desc=Object.getOwnPropertyDescriptor(Array,Symbol.species);assert.sameValue(desc.set,undefined,'setter');assert.sameValue(typeof desc.get,\"function\");verifyNotWritable(Array,Symbol.species,Symbol.iterator);verifyNotEnumerable(Array,Symbol.species);verifyConfigurable(Array,Symbol.species);" Program.helpers = false :=
  by kernel_rfl

theorem getter_name : accepted "var desc=Object.getOwnPropertyDescriptor(Array,Symbol.species);verifyProperty(desc.get,\"name\",{value:\"get [Symbol.species]\",writable:false,enumerable:false,configurable:true,});" Program.helpers = true :=
  by kernel_rfl

theorem wrong_name : accepted "var desc=Object.getOwnPropertyDescriptor(Array,Symbol.species);verifyProperty(desc.get,\"name\",{value:\"[Symbol.species]\",writable:false,enumerable:false,configurable:true,});" Program.helpers = false :=
  by kernel_rfl

theorem restoration : accepted "assert.sameValue(Array.prototype.length,0,\"size\");verifyNotEnumerable(Array.prototype,\"length\");verifyWritable(Array.prototype,\"length\",false,27);verifyNotConfigurable(Array.prototype,\"length\");" Program.helpers = true :=
  by kernel_rfl

theorem nonpositive : accepted "assert.sameValue(Array.prototype.length,0,\"size\");verifyNotEnumerable(Array.prototype,\"length\");verifyWritable(Array.prototype,\"length\",false,0);verifyNotConfigurable(Array.prototype,\"length\");" Program.helpers = false :=
  by kernel_rfl

theorem wrong_initial : accepted "assert.sameValue(Array.prototype.length,1,\"size\");verifyNotEnumerable(Array.prototype,\"length\");verifyWritable(Array.prototype,\"length\",false,27);verifyNotConfigurable(Array.prototype,\"length\");" Program.helpers = false :=
  by kernel_rfl

theorem trailing : accepted "verifyProperty(Array.prototype,Symbol.unscopables,{writable:false,enumerable:false,configurable:true});continue;" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.IteratorMembers

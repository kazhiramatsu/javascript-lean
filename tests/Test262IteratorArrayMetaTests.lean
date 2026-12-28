import Test262IteratorArrayMeta
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArrayMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorArrayMeta.resolved
#print axioms JsProof.Test262.IteratorArrayMeta.located
#print axioms JsProof.Test262.IteratorArrayMeta.Site.found
#print axioms JsProof.Test262.IteratorArrayMeta.inspected
#print axioms JsProof.Test262.IteratorArrayMeta.rejects
#print axioms JsProof.Test262.IteratorArrayMeta.run_iff
#print axioms JsProof.Test262.IteratorArrayMeta.Complete.unique
#print axioms JsProof.Test262.IteratorArrayMeta.accept_iff
#print axioms JsProof.Test262.IteratorArrayMeta.passBoth
#print axioms JsProof.Test262.IteratorArrayMeta.lexAll
#print axioms JsProof.Test262.IteratorArrayMeta.parse
#print axioms JsProof.Test262.IteratorArrayMeta.Program.both
#print axioms JsProof.Test262.IteratorArrayMeta.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem arity : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());verifyProperty(ArrayIteratorProto.next,'length',{value:0,writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem nameField : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());verifyProperty(ArrayIteratorProto.next,'name',{value:'next',writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem mutable : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());verifyProperty(ArrayIteratorProto,'next',{writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem symbolMember : accepted "assert.sameValue(Array.prototype[Symbol.iterator],Array.prototype.values,'id');verifyProperty(Array.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem nonconstructible : accepted "assert.sameValue(isConstructor(Array.prototype[Symbol.iterator]),false);assert.throws(TypeError,()=>{new Array.prototype[Symbol.iterator]();});" Program.both = true :=
  by kernel_rfl

theorem wrongName : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());verifyProperty(ArrayIteratorProto.next,'name',{value:'item',writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem locked : accepted "var ArrayIteratorProto=Object.getPrototypeOf([][Symbol.iterator]());verifyProperty(ArrayIteratorProto,'next',{writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem differentFunctions : accepted "assert.sameValue(Array.prototype[Symbol.iterator],Array.prototype.keys,'id');verifyProperty(Array.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem wrongMode : accepted "assert.sameValue(Array.prototype[Symbol.iterator],Array.prototype.values,'id');verifyProperty(Array.prototype,Symbol.iterator,{writable:true,enumerable:false,configurable:true});" Program.both = false :=
  by kernel_rfl

theorem brokenArrow : accepted "assert.sameValue(isConstructor(Array.prototype[Symbol.iterator]),false);assert.throws(TypeError,()\n=>{new Array.prototype[Symbol.iterator]();});" Program.both = false :=
  by kernel_rfl

theorem badCtor : accepted "assert.sameValue(isConstructor(Array.prototype[Symbol.iterator]),true);assert.throws(TypeError,()=>{new Array.prototype[Symbol.iterator]();});" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorArrayMeta

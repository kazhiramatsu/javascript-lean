import Test262IteratorAsyncMeta
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAsyncMeta
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorAsyncMeta.located
#print axioms JsProof.Test262.IteratorAsyncMeta.inspected
#print axioms JsProof.Test262.IteratorAsyncMeta.rejects
#print axioms JsProof.Test262.IteratorAsyncMeta.run_iff
#print axioms JsProof.Test262.IteratorAsyncMeta.Complete.unique
#print axioms JsProof.Test262.IteratorAsyncMeta.accept_iff
#print axioms JsProof.Test262.IteratorAsyncMeta.passBoth
#print axioms JsProof.Test262.IteratorAsyncMeta.lexAll
#print axioms JsProof.Test262.IteratorAsyncMeta.parse
#print axioms JsProof.Test262.IteratorAsyncMeta.Program.both
#print axioms JsProof.Test262.IteratorAsyncMeta.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem async_arity : accepted "verifyProperty(Array.fromAsync,\"length\",{value:1,writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem async_name : accepted "verifyProperty(Array.fromAsync,\"name\",{value:'fromAsync',writable:false,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem entry : accepted "assert.sameValue(typeof Array.fromAsync,\"function\");verifyProperty(Array,'fromAsync',{writable:true,enumerable:false,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem constructor_form : accepted "assert(!isConstructor(Array.fromAsync));assert.throws(TypeError,()=>new Array.fromAsync());" Program.both = true :=
  by kernel_rfl

theorem wrong_spec : accepted "verifyProperty(Array.fromAsync,\"length\",{value:2,writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem wrong_module : accepted "verifyProperty(Promise.fromAsync,\"name\",{value:'fromAsync',writable:false,enumerable:false,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem missing_proof : accepted "assert.sameValue(typeof Array.fromAsync,\"function\");" Program.helpers = false :=
  by kernel_rfl

theorem helper : accepted "assert(!isConstructor(Array.fromAsync));assert.throws(TypeError,()=>new Array.fromAsync());" Program.helpers = false :=
  by kernel_rfl

theorem parse_arrow : accepted "assert(!isConstructor(Array.fromAsync));assert.throws(TypeError,()\n=>new Array.fromAsync());" Program.both = false :=
  by kernel_rfl

theorem call_expr : accepted "assert(!isConstructor(Array.fromAsync));assert.throws(TypeError,()=>Array.fromAsync());" Program.both = false :=
  by kernel_rfl
end JsProof.Test262.IteratorAsyncMeta

import Test262IteratorScope
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorScope.initial
#print axioms JsProof.Test262.IteratorScope.written
#print axioms JsProof.Test262.IteratorScope.executed
#print axioms JsProof.Test262.IteratorScope.checked_absent
#print axioms JsProof.Test262.IteratorScope.no_repeats
#print axioms JsProof.Test262.IteratorScope.with_missing
#print axioms JsProof.Test262.IteratorScope.picked
#print axioms JsProof.Test262.IteratorScope.finished
#print axioms JsProof.Test262.IteratorScope.Program.exhaustive
#print axioms JsProof.Test262.IteratorScope.run_iff
#print axioms JsProof.Test262.IteratorScope.check_iff
#print axioms JsProof.Test262.IteratorScope.Passed.unique
#print axioms JsProof.Test262.IteratorScope.passBoth
#print axioms JsProof.Test262.IteratorScope.lexAll
#print axioms JsProof.Test262.IteratorScope.parse
#print axioms JsProof.Test262.IteratorScope.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem successive : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(Object.getPrototypeOf(unscopables),null);assert.sameValue(unscopables.keys,true);verifyProperty(unscopables,\"keys\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.flatMap,true);verifyProperty(unscopables,\"flatMap\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.entries,true);verifyProperty(unscopables,\"entries\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.toSorted,true);verifyProperty(unscopables,\"toSorted\",{writable:true,enumerable:true,configurable:true});" = true :=
  by kernel_rfl

theorem one : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(unscopables.toSpliced,true);verifyProperty(unscopables,\"toSpliced\",{writable:true,enumerable:true,configurable:true});" = true :=
  by kernel_rfl

theorem loop : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"values\",\"flat\"]){verifyProperty(unscopables,unscopable,{value:true,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"with\"));" = true :=
  by kernel_rfl

theorem seen_deleted : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"values\",\"flat\"]){verifyProperty(unscopables,unscopable,{value:true,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"at\"));" = true :=
  by kernel_rfl

theorem seen_live : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"values\",\"flat\"]){verifyProperty(unscopables,unscopable,{value:true,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"keys\"));" = false :=
  by kernel_rfl

theorem bad_slot : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"with\",\"flat\"]){verifyProperty(unscopables,unscopable,{value:true,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"with\"));" = false :=
  by kernel_rfl

theorem nonexistent : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(unscopables.unknown,true);verifyProperty(unscopables,\"unknown\",{writable:true,enumerable:true,configurable:true});" = false :=
  by kernel_rfl

theorem wrong_value : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(Object.getPrototypeOf(unscopables),null);assert.sameValue(unscopables.keys,false);verifyProperty(unscopables,\"keys\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.flatMap,true);verifyProperty(unscopables,\"flatMap\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.entries,true);verifyProperty(unscopables,\"entries\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.toSorted,true);verifyProperty(unscopables,\"toSorted\",{writable:true,enumerable:true,configurable:true});" = false :=
  by kernel_rfl

theorem wrong_name : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(Object.getPrototypeOf(unscopables),null);assert.sameValue(unscopables.keys,true);verifyProperty(unscopables,\"flat\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.flatMap,true);verifyProperty(unscopables,\"flatMap\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.entries,true);verifyProperty(unscopables,\"entries\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.toSorted,true);verifyProperty(unscopables,\"toSorted\",{writable:true,enumerable:true,configurable:true});" = false :=
  by kernel_rfl

theorem bad_attr : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(Object.getPrototypeOf(unscopables),null);assert.sameValue(unscopables.keys,true);verifyProperty(unscopables,\"keys\",{writable:true,enumerable:false,configurable:true});assert.sameValue(unscopables.flatMap,true);verifyProperty(unscopables,\"flatMap\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.entries,true);verifyProperty(unscopables,\"entries\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.toSorted,true);verifyProperty(unscopables,\"toSorted\",{writable:true,enumerable:true,configurable:true});" = false :=
  by kernel_rfl

theorem twice : accepted "var unscopables=Array.prototype[Symbol.unscopables];assert.sameValue(unscopables.values,true);verifyProperty(unscopables,\"values\",{writable:true,enumerable:true,configurable:true});assert.sameValue(unscopables.values,true);verifyProperty(unscopables,\"values\",{writable:true,enumerable:true,configurable:true});" = false :=
  by kernel_rfl

theorem twice_loop : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"values\",\"at\"]){verifyProperty(unscopables,unscopable,{value:true,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"with\"));" = false :=
  by kernel_rfl

theorem bad_body : accepted "var unscopables=Array.prototype[Symbol.unscopables];for(const unscopable of [\"at\",\"values\",\"flat\"]){verifyProperty(unscopables,unscopable,{value:false,writable:true,configurable:true})};assert(!Object.prototype.hasOwnProperty.call(unscopables,\"with\"));" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorScope

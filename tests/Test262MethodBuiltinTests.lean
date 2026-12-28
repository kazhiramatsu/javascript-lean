import Test262MethodBuiltin
import Test262Reflexivity
import Test262IteratorAsyncMeta

/-!
Synthetic values, wrong operands, and an edition boundary.
The compact method projection agrees with the iterator realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 1400000
theorem same_method :
    (IteratorAsyncMeta.start .plain).heap.node IteratorMembers.asyncId =
      some (Example.subject .fromAsync) ∧
    IteratorAsyncMeta.Located .plain :=
  ⟨rfl,IteratorAsyncMeta.located .plain⟩

#print axioms JsProof.Test262.MethodBuiltin.lexAll
#print axioms JsProof.Test262.MethodBuiltin.parse
#print axioms JsProof.Test262.MethodBuiltin.verify
#print axioms JsProof.Test262.MethodBuiltin.registered
#print axioms JsProof.Test262.MethodBuiltin.method
#print axioms JsProof.Test262.MethodBuiltin.script_var
#print axioms JsProof.Test262.MethodBuiltin.preserved
#print axioms JsProof.Test262.MethodBuiltin.preserved_path
#print axioms JsProof.Test262.MethodBuiltin.Live.after
#print axioms JsProof.Test262.MethodBuiltin.initialize_alias
#print axioms JsProof.Test262.MethodBuiltin.verify_iff
#print axioms JsProof.Test262.MethodBuiltin.observed
#print axioms JsProof.Test262.MethodBuiltin.verified
#print axioms JsProof.Test262.MethodBuiltin.Example.paths
#print axioms JsProof.Test262.MethodBuiltin.Example.live
#print axioms JsProof.Test262.MethodBuiltin.Example.declared
#print axioms JsProof.Test262.MethodBuiltin.Example.fresh
#print axioms JsProof.Test262.MethodBuiltin.Example.declared_script
#print axioms JsProof.Test262.MethodBuiltin.realized
#print axioms JsProof.Test262.MethodBuiltin.passBoth
#print axioms JsProof.Test262.MethodBuiltin.edition_distinct
#print axioms JsProof.Test262.MethodBuiltin.same_method

def accepted (source : String) (edition : Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (verify edition)
  | _ => false

theorem read_alias : accepted "var parse=JSON.parse;assert(Object.isExtensible(parse));assert.sameValue(typeof parse,'function');assert.sameValue(Object.prototype.toString.call(parse),'[object Function]');assert.sameValue(Object.getPrototypeOf(parse),Function.prototype);assert.sameValue(parse.hasOwnProperty('prototype'),false);" false = true := by
  kernel_rfl

theorem earlier_edition : accepted "assert(Object.isExtensible(JSON.rawJSON));assert.sameValue(Object.getPrototypeOf(JSON.rawJSON),Function.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(JSON.rawJSON,'prototype'),undefined);" false = false := by
  kernel_rfl

theorem raw : accepted "assert(Object.isExtensible(JSON.rawJSON));assert.sameValue(Object.getPrototypeOf(JSON.rawJSON),Function.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(JSON.rawJSON,'prototype'),undefined);" true = true := by
  kernel_rfl

theorem wrong_parent : accepted "assert(Object.isExtensible(JSON.rawJSON));assert.sameValue(Object.getPrototypeOf(JSON.rawJSON),Object.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(JSON.rawJSON,'prototype'),undefined);" true = false := by
  kernel_rfl

theorem mixed_method : accepted "assert(Object.isExtensible(JSON.isRawJSON));assert.sameValue(Object.getPrototypeOf(JSON.rawJSON),Function.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(JSON.rawJSON,'prototype'),undefined);" true = false := by
  kernel_rfl

theorem wrong_tag : accepted "var parse=JSON.parse;assert(Object.isExtensible(parse));assert.sameValue(typeof parse,'function');assert.sameValue(Object.prototype.toString.call(parse),'[object Object]');assert.sameValue(Object.getPrototypeOf(parse),Function.prototype);assert.sameValue(parse.hasOwnProperty('prototype'),false);" false = false := by
  kernel_rfl
end JsProof.Test262.MethodBuiltin
